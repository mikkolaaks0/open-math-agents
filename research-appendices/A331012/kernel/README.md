# A331012:n kolmen seuraavan ennätyksen Lean-todistus

Kokonaislukusivuiselle kolmiolle olkoon A kuusitoista kertaa kolmion pinta-alan neliö. Jonossa A331012 luetellaan ne A:n arvot, joilla tämän luvun antavien eri kolmioiden lukumäärä saavuttaa uuden ennätyksen. Sivut järjestetään pienimmästä suurimpaan.

| Jonon indeksi | A | Kolmioita |
|---|---:|---:|
| 20 | 226 195 200 | 42 |
| 21 | 230 630 400 | 52 |
| 22 | 372 556 800 | 55 |

`src/HeronSolution.lean` todistaa väitteen alkuperäisen OMA-lausuman täsmällisessä tyypissä. Lean 4.33.1 tarkisti kaikki 35 varmenneryhmää sekä niiden yhdistelmän. Pääteoreeman aksioomatarkistuksen tulos on `[propext, Classical.choice, Quot.sound]`.

Todistus muuntaa kolmioiden sivut kolmeksi kokonaislukuparametriksi, joista Heronin kaava antaa A:n. Ylärajaan asti sallittuja parametrikolmikoita on 1 060 532. Jokaiselle 274 pinta-alavälille on oma järjestetty lista koodattuja kolmikoita. Lean tarkistaa jokaisen koodin pinta-alan, järjestyksen ja saman pinta-alan esiintymiskertojen ylärajan. Koodien erillisyys ja kokonaismäärä todistavat luettelon kattavan kaikki sallitut kolmikot. Lisäksi Lean laskee täsmälliset esitysmäärät kaikilla 22 ennätysarvolla ja johtaa väitteen jonon järjestysluvuista.

## Tarkistuksen toistaminen

Pura ZIP omaan hakemistoonsa. Käytä projektia, jossa on Lean 4.33.1 ja valmiiksi käännetty Mathlib-versio `0df444a360eaa60ab8c11dca51a86af692955474`. Käytetyn formal-conjectures-projektin versio oli `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

Aja kyseisen projektin hakemistossa seuraava komento ja korvaa tiedostopolku puretun paketin polulla.

```text
lake env python /polku/purettuun/pakettiin/verify.py
```

Tarkistin vertaa lähteiden SHA-256-tiivisteet ja kääntää moduulit riippuvuusjärjestyksessä paketin omaan `build`-hakemistoon. Viimeinen tuloste kertoo `OMA.solution`-teoreeman aksioomat. Mukaan kopioidussa alkuperäisessä OMA-lausumassa on projektin jättämä `sorry`-paikkamerkki. Pääteoreema käyttää kyseisen lausuman tyyppiä. Sen aksioomalista vahvistaa todistuksen olevan riippumaton paikkamerkistä.
