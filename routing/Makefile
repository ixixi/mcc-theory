.PHONY: all paper check clean
all: check paper
paper:
	pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
	pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
check:
	python3 verify.py --check
	python3 specimen.py
clean:
	rm -f main.log main.out main.aux main.toc
