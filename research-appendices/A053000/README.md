# A053000 välillä 20 001–100 000

Jokaisella (20,001 le n le 100,000) välillä ((n^2,n^2+225]) on alkuluku. Pienimmän neliön ylittävän alkuluvun etäisyyden suurin arvo tällä välillä on 225, ja se saavutetaan kohdassa (n=87,598). Tulos antaa A053000:n totienttirajan samalla välillä.

- [SquarePrimeWitness.lean](SquarePrimeWitness.lean) tarkistaa alkulukutodistajan jokaiselle 80 000 neliölle. Todistajaerien tulojen yhteistekijättömyys ja pienten jakajien kattavuus tarkistetaan Lean-ytimessä.
- [SquareGapLower.lean](SquareGapLower.lean) tarkistaa aidon jakajan kullekin 224 peräkkäiselle luvulle neliön (87,598^2) jälkeen.
- [SquareTotientBound.lean](SquareTotientBound.lean) johtaa alkulukuvälistä väitteen (a(n)le 1+arphi(n)) vastaavilla (n):n arvoilla.
- [SquareGapResult.lean](SquareGapResult.lean) kokoaa todistukset ja osoittaa, että raja 225 saavutetaan.

`python make_square_witness.py` muodostaa [lähdepohjasta](SquarePrimeWitness.lean.in) saman Lean-varmenteen. Seulonta valitsee todistajat. Lean tarkistaa niiden kelpoisuuden itsenäisesti. Käännä kolme ensimmäistä moduulia Lean 4.33.1:llä projektin kiinnitetyissä riippuvuuksissa ja tarkista sitten `SquareGapResult.lean` niiden tuottamilla moduuleilla.

[Katalogin reduktio](../../reductions/OeisA53000.conjecture.R1.H2.R2.lean) sisällyttää varmenteen ja rajaa seuraavan äärellisen hypoteesin neliöalkukohtiin.
