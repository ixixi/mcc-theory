.PHONY: all paper check audit figures supplements clean lean verify
all: check paper
paper:
	cd paper && pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
	cd paper && pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
lean:
	lake build
	lake env lean checks/Verify.lean
verify: lean audit paper
check:
	python3 -B treelab/test_tree.py
	python3 -B circuitlab/audit_tree.py --check
	python3 -B reuselab/replay.py
	python3 -B reuselab/support.py
	python3 -B reuselab/check_lemmas.py
	python3 -B reuselab/sweep.py
	python3 -B bridge/price.py
	$(MAKE) -C routing check
audit: check
	$(CXX) -O3 -std=c++17 bridge/census.cpp -o bridge/census
	./bridge/census >bridge/observed.txt
	diff -u bridge/census.txt bridge/observed.txt
figures:
	python3 -B figure.py
supplements:
	$(MAKE) -C routing paper
	sh bridge/build.sh
clean:
	rm -f paper/main.log paper/main.out paper/main.aux paper/main.toc bridge/census bridge/observed.txt bridge/allocation.aux bridge/allocation.out bridge/allocation.log
	$(MAKE) -C routing clean
