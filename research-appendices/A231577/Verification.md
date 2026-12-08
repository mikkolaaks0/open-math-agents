# Paikalliset varmennukset

Mittaukset tehtiin Windowsin Lean 4.33.1:llä ja projektin kiinnittämällä mathlib-versiolla. Molempiin tiedostoihin lisättiin tarkistuksessa projektin täsmällinen lausumavahti sekä `#print axioms OMA.solution`. Alkuperäiset tiedostot läpäisivät myös projektin `tools/lint.py`-tarkistuksen.

| Tehtävä | Tulos | Lean-tiedosto | Ajoaika | Huippumuisti |
|---|---|---:|---:|---:|
| A231577, syötteet 481–3873 | 3 393 syötettä varmennettu | 248 189 tavua | 8 min 28 s | 5 668 MiB |
| A262403, neljäs konjektuuri, rajaus 40:een | 780 välin murto-osat ja ainoa yhtäsuuruus varmennettu | 30 232 tavua | 26,17 s | 4 050 MiB |

Molemmat tarkistukset palauttivat paluukoodin 0. Sallittujen aksioomien luettelo oli molemmilla `propext`, `Classical.choice` ja `Quot.sound`. A262403:n lopullinen ajo käytti yhtä säiettä ja Lean-option `--memory=6000` mukaista rajaa. Muistiluvut ovat Windowsin prosessin suurimpia havaittuja working set -arvoja. Linuxin projektipalvelimen mittaus on erillinen.

A231577:n kaikki alkuluvut varmennettiin lisäksi Pythonin standardikirjastolla tiedostoista `certificates.json` ja `verify_certificates.py`. GitHubissa on tuosta osatehtävästä yhtä yläaskelta laajempi avoin ratkaisu, PR 92860.

A262403:n aiempi reduktio 83398 raportoi äärellisen kokeen tuloksen. Varmennettu osatulos todistaa sen muodollisesti. Poikkeus on välipari (2, 5) ja (4, 4), summat ovat 5/4 ja 1/4. A262403:n lopullisen Lean-tiedoston SHA-256 on `e03c0d3d69836c9e3c51af5be3f1747ec06b57a87b4282ad8b189bd31a957e9c`.

DavidHallgren avasi 29.11.2026 klo 19.02 Suomen aikaa samalle A262403-osatavoitteelle PR:n 109768. Myös tämän PR:n commit `3940a782a98efc56260da64c042179c46cbd48bc` läpäisi paikallisen riippumattoman tarkistuksen 6 000 Mt:n rajalla. Ajo kesti 2 min 47 s ja sen huippu oli 4 588 MiB. Koneen muu työkuorma vaihteli ajojen välillä.

Oma ratkaisu tallennettiin vain paikalliseen haaraan `archive/oeis-a262403-intervals`. Commit on `ee5a2b3f7c9e78f0f3cf96650a2314fe363cd732`. Se lisää yhden tiedoston. Tarkistettu main-commit `a12a134defc06718568828ed0dfc1e541c46db85` sisälsi tarvittavan reduktion.
