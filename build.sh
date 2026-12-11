#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1796256000 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode fpp-shapes.tex > build.log || { tail -35 build.log; exit 1; }
done
if grep -v '^Package epstopdf Warning: Shell escape feature is not enabled.' build.log | grep -E 'Warning:|Overfull|Underfull|undefined references'; then
  exit 1
fi
grep 'Output written' build.log
