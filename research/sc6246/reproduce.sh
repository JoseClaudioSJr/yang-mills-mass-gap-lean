#!/bin/sh
# Reproduce all SC6246 checks that need only python3 and a C++17 compiler.
set -e
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
echo "== certificates (exact rational arithmetic)"
cd "$here/certificates"
python3 -I geometry.py | diff - geometry_saida.txt && echo "geometry: OK"
python3 -I sc6246.py | diff - saida6246.txt && echo "sc6246 (beta<=0.6246): OK"
python3 -I sc6246.py --fallback | diff - saida6243_fallback.txt && echo "fallback (beta<=0.6243): OK"
python3 -I transporte6246.py | diff - transporte6246_saida.txt && echo "transport T=501/2000: OK"
echo "== consequences (Corollaries 1.3, 1.4)"
cd "$here/consequences"
python3 -I consequences.py | diff - consequences_saida.txt && echo "consequences: OK"
cd "$here/certificates"
echo "== exact counts up to length 28 (torus 30)"
${CXX:-c++} -O3 -std=c++17 count28_checked.cpp -o "$work/count28"
"$work/count28" > "$work/c28.txt" 2> "$work/m28.txt"
diff "$work/c28.txt" counts28.txt && diff "$work/m28.txt" moments28.txt && echo "counts28: OK"
echo "== independent recount up to length 60 (mod 3 primes + CRT)"
cd "$here/independent_checks"
${CXX:-c++} -O3 -std=c++17 c60.cpp -o "$work/c60" -lpthread
"$work/c60" > "$work/c60_out.txt"
python3 -I crt60.py "$work/c60_out.txt" ../certificates/counts60.txt
${CXX:-c++} -O3 -std=c++17 n60_all_labels.cpp -o "$work/n60" -lpthread
"$work/n60" > "$work/n60_out.txt"
python3 -I crt_nall.py "$work/n60_out.txt" ../certificates/counts60.txt
echo "== done; temporary files in $work"
