# 数値誤差と符号の接点

[補遺 PDF](allocation.pdf) と [TeX](allocation.tex) は主論文とは別に読める。TT の切断に基づく下界、誤差伝播、BITA 形式の固定費、有限個の候補からの誤差制約付き選択、再利用する処理の集合選択を扱う。各論点で仮定と限界を明記した。特に独立な処理の効果と、組み合わせて初めて効くマクロを分ける。

このディレクトリで実行する。

~~~sh
python3 price.py
c++ -std=c++17 -O3 census.cpp -o census
./census > observed.txt
diff -u census.txt observed.txt
sh build.sh
~~~

price.py は小さな問題で下界・上界・選択の妥当性を有理数と全探索で検算する。MCC10 実機の探索は別のヒューリスティックである。census.cpp は本論第6節の総幅40かつ各幅1〜32のケースを全列挙し、物理ビットをタグ付けして独立に追跡する。A からの転送回数で出力を分類するため、../routing/expected.json とは表示順が違う。A の転送が7回なら最初に終わる語は B、5回または6回なら A。ログ上の採用確率や時間短縮率はこの計数からは決まらない。
