/* IRIX 6 uses the big-endian N64 ABI with the mips64 backend. */
#define CPPADD { "-Dunix", "-Dsgi", "-D__SVR4", "-D__unix", "-D__sgi", \
	"-D__ELF__", "-D_SGI_SOURCE", NULL }

#if defined(mach_mips64)
#define CPPMDADD { "-Dmips", "-D__mips=3", "-D__mips__", "-D_MIPSEB", \
	"-D__MIPSEB__", "-D_MIPS_ISA=3", "-D_ABI64=3", "-D_MIPS_SIM=_ABI64", \
	"-D_MIPS_FPSET=32", "-D_MIPS_SZINT=32", "-D_MIPS_SZLONG=64", \
	"-D_MIPS_SZPTR=64", "-D_LP64", "-D__LP64__", NULL }
#else
#error defines for arch missing
#endif

#ifndef LIBDIR
#define LIBDIR "/usr/lib64/"
#endif
#define CRT0 "crt1.o"
#define CRTN "crtn.o"
#define CRTI 0
#define CRTBEGIN 0
#define CRTEND 0
#define CRTBEGIN_S 0
#define CRTEND_S 0
#define CRTBEGIN_T 0
#define CRTEND_T 0
#define GCRT0 0
#define RCRT0 0
#define DEFLIBS { "-lc", NULL }

#define NO_AS_V
#define TARGET_ASFLAGS \
	{ &one, 1, "-64" }, \
	{ &one, 1, "-mips3" }, \
	{ &one, 1, "-nocpp" },
#define TARGET_LDFLAGS \
	{ &one, 1, "-64" }, \
	{ &one, 1, "-mips3" },
