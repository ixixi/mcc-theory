#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 price.py
for i in 1 2;do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error allocation.tex;done
