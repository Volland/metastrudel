#!/bin/bash
# Mutation check for the front-end tests (add-query-frontends 8.2, 8.4).
# usage: scripts/mutation-check.sh NAME FILE OLDFILE NEWFILE CARGO_TEST_ARGS...
# Replaces the text of OLDFILE by that of NEWFILE in FILE (a Lean source), turns the `#guard`s
# of the front-end Lean tests into printed `#eval`s so the mutant reaches Rust, rebuilds the
# Lean library and runs `cargo test CARGO_TEST_ARGS` (do not start them with `test`). Logs go
# to $MUT_LOG_DIR (default: a temporary directory); every edited file is restored with git.
cd "$(git rev-parse --show-toplevel)"
S=${MUT_LOG_DIR:-${TMPDIR:-/tmp}}
name=$1; file=$2; old=$3; new=$4; shift 4
python3 - "$file" "$old" "$new" <<'P'
import sys
f,o,n=sys.argv[1:4]
s=open(f).read(); o=open(o).read().rstrip("\n"); n=open(n).read().rstrip("\n")
assert s.count(o)==1,(s.count(o),o)
open(f,'w').write(s.replace(o,n))
P
# the mutant must reach Rust, so the Lean guards that would reject it are only printed
TESTS=$(git ls-files 'lean/Metastrudel/Frontend/*Tests.lean')
for t in $TESTS; do python3 - "$t" <<'P'
import sys,re
f=sys.argv[1]; s=open(f).read()
tok='#sg'+re.sub(r'[^A-Za-z]','',f)
s=re.sub(r'^#guard ', tok+' ', s, flags=re.M)
lines=s.split('\n'); last=max(i for i,l in enumerate(lines) if l.startswith('import '))
lines.insert(last+1, 'macro "'+tok+' " t:term : command => `(#eval ($t : Bool))')
open(f,'w').write('\n'.join(lines))
P
done
(cd lean && lake build metastrudel_lean > $S/mut-$name.lake.log 2>&1; echo "lake rc=$?" >> $S/mut-$name.lake.log)
timeout 3000 cargo test "$@" > $S/mut-$name.log 2>&1
echo "rc=$?" >> $S/mut-$name.log
git checkout -- "$file" $TESTS
