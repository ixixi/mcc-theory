# Transfer domains of bit-routing programs

MCC10 の整数フィールドを扱う命令列に絞った理論論文のプレプリント。本文・全証明は main.tex と main.pdf、先行研究の位置付けは related.tex にある。原稿は英語。新規性と形式証明は未確定。

- 主軸は固定プログラムの適用域の幾何と数え上げ。二つの生きたレジスタで、凸被覆に指数個の成分を要する例を構成した。同時に、レジスタ数と語幅が有界なら適用可能な幅列の総数を多項式時間で数えられる。
- 具体例の M49 は実際の命令49の展開である。総幅40、各幅1〜32の8フィールドで、15,380,929通りのうち9,823,370通りに適用可能。この比率は実データ分布の転移成功率を意味しない。
- ../bridge/ は数値配分の補足検討。本文とは独立に査読する。

## 再現

Python 3.10 以上の標準ライブラリで make check を実行する。assert を有効にし、-O は付けない。make paper は通常の TeX Live に含まれる pdflatex、lmodern、amsmath、amsthm、microtype、booktabs、geometry、fancyhdr、hyperref を使う。make は両方を実行する。

verify.py は別実装の逐次シミュレータ、幅列計数DP、共通命令列の幅優先探索を含み、expected.json は照合用の固定出力。specimen.py は抜粋した命令列の展開と40個の単位ベクトルの往復を検証する。完全な MCC10 研究版を用意した場合、python3 specimen.py --snapshot /path/to/mcc10 で原記録との一致も照合できる。論文単体の再現には不要。

PROOF_AUDIT.md に依存関係・査読観点と形式化の着手順を記す。外部公開前に著者名、ライセンス、引用、研究版の識別子を著者が確認すること。
