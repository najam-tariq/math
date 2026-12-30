# Web edition

Build the catalogue and full articles from a clean checkout. The source is the LaTeX in each manuscript folder. The pages use MathML, local fonts, direct links and per-paper citation metadata. The site has no JavaScript dependency.

Use Python 3.10 or newer, lxml and Pandoc 3.6 or newer. From the repository root:

~~~sh
python3 -B lean/verify.py
python3 -B .github/scripts/build_site.py --output ../math-site --base-url https://najam-tariq.github.io/math/
python3 -B .github/scripts/check_site.py ../math-site --base-url https://najam-tariq.github.io/math/
~~~

Choose an empty output directory. Use the same intended public address in both commands. The address sets the canonical links, citation PDF URLs and sitemap. The files can be opened locally from the generated index. These commands do not publish them.

The article date comes from the proof record in the manuscript manifest. The JSON-LD citation identifies the source question. A DOI for the source question belongs to the cited work.

The OpenType files are the unmodified [Latin Modern](https://ctan.org/pkg/lm) and [Latin Modern Math](https://ctan.org/pkg/lm-math) fonts. See the [text font license](fonts/lm-LICENSE.txt) and [math font license](fonts/lm-math-LICENSE.txt).
