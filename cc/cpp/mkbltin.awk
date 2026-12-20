#!/usr/bin/awk -f

BEGIN { print "/* AUTO-GENERATED */"; }

/bitable\[\]/ {
	start = 1;
	print "char *binames[] = {";
	next;
}

/atax\[GCC_ATYP_MAX\]/ {
	start = 1;
	print "char *ataxnames[] = {";
	next;
}

/^};/{
	if (start) {
		print "0,";
		print "};";
	}
	start = 0;
	next;
}

{
	if (start == 0)
		next;
	if ($1 == "#")
		next;
	for (i = 1; i <= NF; i++) {
		if (substr($i, 1, 1) != "\"")
			continue;
		if (substr($i,2,2) == "__")
			print "\"" substr($i,4);
		else
			print $i;
		if (substr($i,length($i),1) != ",")
			print ",";
	}
}
