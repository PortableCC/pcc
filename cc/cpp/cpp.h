/*	$Id$	*/

/*
 * Copyright (c) 2004,2010 Anders Magnusson (ragge@ludd.luth.se).
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions
 * are met:
 * 1. Redistributions of source code must retain the above copyright
 *    notice, this list of conditions and the following disclaimer.
 * 2. Redistributions in binary form must reproduce the above copyright
 *    notice, this list of conditions and the following disclaimer in the
 *    documentation and/or other materials provided with the distribution.
 *
 * THIS SOFTWARE IS PROVIDED BY THE AUTHOR ``AS IS'' AND ANY EXPRESS OR
 * IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES
 * OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.
 * IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR ANY DIRECT, INDIRECT,
 * INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT
 * NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
 * DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
 * THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
 * (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF
 * THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
 */

#include <stdio.h>	/* for debug/printf */
#if LIBVMF
#include <vmf.h>
#endif

typedef unsigned char usch;

extern	int	trulvl;
extern	int	flslvl;
extern	int	elflvl;
extern	int	elslvl;
extern	int	dflag;
extern	int	tflag, Aflag, Cflag, Pflag, Tflag;
extern	int	Mflag, dMflag, MPflag, MMDflag;
extern	char	*Mfile, *MPfile;
extern	int	defining, inclevel;
extern	int	escln;	/* escaped newlines, to be added */

/* args for lookup() */
#define FIND    0
#define ENTER   1

/* buffer used internally */
#if SIZEOF_INT_P == 2 || LIBVMF
#define CPPL2	7
#else
#define CPPL2	14
#endif

#define	CPPBUF		(1 << CPPL2)
#if CPPBUF < 1024
#define	MINBUF	1024	/* must be == BYTESPERSEG */
#else
#define	MINBUF	CPPBUF
#endif

#define	MAXARGS	128	/* Max # of args to a macro. Should be enough */
#define	MAXIDSZ	63	/* Max length of C99 identifier; 5.2.4.1 */

#define	FUNLIKE	0
#define	CTRLOC	1	/* __COUNTER__ */
#define	DEFLOC	2	/* defined */
#define	PRAGLOC	3	/* _Pragma */
#define	LINLOC	4	/* __LINE__ */
#define	FILLOC	5	/* __FILE__ */
#define	TIMLOC	6	/* __TIME__ */
#define	DATLOC	7	/* __DATE__ */
#define	HASALOC	8	/* __has_attribute */
#define	HASBLOC	9	/* __has_builtin */
#define OBJCT	10
#define VARG	11	/* has varargs */

/* The following must be > MAXARGS since they are following WARN */
#define C99ARG	253	/* C99 vararg */
#define GCCARG	254	/* gcc vararg that may be replaced with 0 */

#define WARN	1	/* SOH, not legal char */
#define CONC	2	/* STX, not legal char */
#define SNUFF	3	/* ETX, not legal char */
#define	BLKID	4	/* EOT, not legal char */
#define	BLKID2	5	/* ENQ, not legal char */

/* Used in macro expansion */
#define	L2MAX	64			/* max index into blocker pages */

/* quick checks for some characters */
#define C_SPEC	0001		/* for fastscan() parsing */
#define C_2	0002		/* for yylex() tokenizing */
#define C_WSNL	0004		/* [ \t\r\n] */
#define	C_PACK	0010		/* [\0\\\?\r] */
#define C_ID	(C_ID0|C_DIGIT)	/* [_a-zA-Z0-9] */
#define C_ID0	0020		/* [_a-zA-Z] */
#define C_Q	0040		/* [\0/] */
#define C_DIGIT	0100		/* [0-9] */
#define C_ESTR	0200		/* [\0\n\\\'\"] */

extern char cppmap[];
enum { F_STR = 1, F_SLASH, F_NUM, F_DOT, F_LU, F_ID0, F_BID };
#define F_TYP(x)  cppmap[(unsigned char)x]
#define F_ISID0(x) (F_TYP(x) == F_LU || F_TYP(x) == F_ID0)
#define F_ISID(x) (F_TYP(x) == F_NUM || F_TYP(x) == F_LU || F_TYP(x) == F_ID0)
#define F_ISWS(x) ((x) == ' ' || (x) == '\t')
#define F_ISWSNL(x) (F_ISWS(x) || (x) == '\n')

extern short spechr[];

#define ISSPEC(x)	(spechr[(int)(x)] & (C_SPEC))
#define ISC2(x)		(spechr[(int)(x)] & (C_2))
#define ISWSNL(x)	(spechr[(int)(x)] & (C_WSNL))
#define ISWS(x)		((x) == '\t' || (x) == ' ')
#define ISPACK(x)	(spechr[(int)(x)] & C_PACK)
#define ISID(x)		(spechr[(int)(x)] & C_ID)
#define ISID0(x)	(spechr[(int)(x)] & C_ID0)
#define	ISDIGIT(x)	(spechr[(int)(x)] & C_DIGIT)
#define	ISCQ(x)		(spechr[(int)(x)] & C_Q)
#define	ISESTR(x)	(spechr[(int)(x)] & C_ESTR)

/* buffer definition */
#define	BNORMAL	0	/* standard buffer */
#define	BINBUF	2	/* read data from input files */
struct iobuf {
	usch *buf;
	int cptr;	/* current pointer */
	int bsz;	/* bufsize */
	unsigned int ro:1, inuse:1, type:4;
};
struct iobuf *getobuf(int);
void putob(struct iobuf *ob, int ch);
void bufree(struct iobuf *iob);

#if LIBVMF
extern struct vspace ibspc;
#endif

/*
 * struct used to keep track of a line and where in a line we currently are.
 */
struct rdline {
	FILE *fp;
	char *line;	/* Beginning of current line */
	char *curpos;	/* Current position in line */
	size_t alen;	/* Allocated buffer size for line (getline) */
	ssize_t len;	/* Length of current line */
};

/*
 * definition for include file info
 */
struct includ {
	struct includ *next;
	const usch *fname;	/* current fn, changed if #line found */
	const usch *orgfn;	/* current fn, not changed */
	int lineno;
	int opend, oinp;
	usch *opbeg;
	int maxend;
	int idx;
	void *incs;
	struct rdline *rdp;
};
#define INCINC 0
#define SYSINC 1

extern struct includ *ifiles;
extern usch *pbeg, *pend, *outp, *inp;

/* Symbol table entry  */
struct symtab {
	struct symtab *next;
	const usch *namep;
	long	macoff;		/* macro position in temp file */
	const usch *file;
	int line;
	char type;	/* macro type */
	unsigned char narg;	/* # of args (if feasible) */
};

#define	SYMHSZ	255
extern struct symtab *symhsh[SYMHSZ];

/*
 * Struct used in parse tree evaluation.
 * op is one of:
 *	- number type (NUMBER, UNUMBER)
 *	- zero (0) if divided by zero.
 */
struct nd {
	int op;
	union {
		long long val;
		unsigned long long uval;
		struct iobuf *ob;
	} n;
};
extern struct nd yynode;

#define nd_val n.val
#define nd_uval n.uval
#define nd_ob n.ob

enum { NUMBER = 257, UNUMBER, LS, RS, EQ, NE, STRING, WSPACE, CMNT, IDENT,
	OROR, ANDAND, DEFINED, LE, GE };

#define	SLO_IGNOREWS	001

struct symtab *lookup(const usch *namep, int enterf);
struct blocker;
struct iobuf *submac(struct symtab *nl, int, struct iobuf *, int);
struct iobuf *kfind(struct symtab *nl);
void ppdir(char *);

void define(void);
void include(void);
void include_next(void);
void line(void);

/* tempfile functions */
struct rdline *templine(struct rdline *rdl);
struct rdline *tempfile(FILE *);
void tempclose(struct rdline *);

void pushfile(FILE *fp, const usch *fn, int idx, void *incs);
void prtline(int nl);
int yylex(void);
void cunput(int);
int yyparse(void);
void putch(int);
void putstr(const usch *s);
void putblk(const char *s, const char *e);
usch *sheap(const char *fmt, ...);
struct iobuf *bsheap(struct iobuf *, const char *fmt, ...);
struct iobuf *strtobuf(const usch *str, struct iobuf *iob);
struct iobuf *buftobuf(struct iobuf *in, struct iobuf *iob);
void warning(const char *fmt, ...);
void error(const char *fmt, ...);
int cinput(void);
int inc2(void);
void Ccmnt2(struct iobuf *, int);
usch *bufid(int ch, struct iobuf *);
usch *readid(int ch);
void faststr(int bc, struct iobuf *);
void *xrealloc(void *p, int sz);
void *xmalloc(int sz);
void fastscan(void);
void cntline(void);
int inpbuf(void);
