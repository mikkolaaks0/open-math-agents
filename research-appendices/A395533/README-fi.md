# Vastaesimerkki OEIS-jonon A395533 kasvavuudelle

Hartmut F. W. Hoftin konjektuuri kumoutuu ensimmäisen kerran kohdassa **n = 13**. Luku a(n) on ensimmäinen indeksi, josta alkaa täsmälleen n peräkkäisen parittoman luvun jakso jonossa A237271. A237271 laskee jakajasumman symmetrisen esityksen osat. Jakson molemmilla puolilla on parillinen luku, paitsi jos jakso alkaa heti indeksistä 1. [OEIS A395533](https://oeis.org/A395533) · [OEIS A237271](https://oeis.org/A237271)

| Jakson pituus n | Alkukohta a(n) | Viimeinen jaksoon kuuluva indeksi |
|---:|---:|---:|
| 12 | 2 477 402 378 | 2 477 402 389 |
| 13 | 11 890 646 440 | 11 890 646 452 |
| 14 | 5 591 723 860 | 5 591 723 873 |

Kumoamiseen riittää havaita ensimmäinen 14:n jakso ja sulkea pois kaikki sitä aikaisemmat 13:n jaksot. Tarkan arvon a(13) määritys jatkaa samaa laskua yli kuusi miljardia indeksiä pidemmälle.

## Miten lasku tehtiin

Ensimmäinen ohjelma laskee kuvion keskileveyden. Vastinpareina esiintyvät sivuosat tuottavat parillisen määrän osia. Osien kokonaismäärä on siis pariton täsmälleen silloin, kun keskellä on osa eli keskileveys on positiivinen. Luvulla j on vaikutusta leveyteen indekseissä j(j+1)/2, j(j+1)/2+j, j(j+1)/2+2j ja niin edelleen. Pariton j kasvattaa leveyttä yhdellä ja parillinen j pienentää sitä yhdellä. Näiden lisäysten ja vähennysten seula laskee kunkin indeksin tarkalleen. [Leveyksien kaava A249223:ssa](https://oeis.org/A249223) · [Lähtöjonon kaava A237048:ssa](https://oeis.org/A237048)

Toinen ohjelma merkitsee samat indeksit suoraan kertolaskuilla. Kirjoitetaan indeksi muodossa k = 2ˢm, missä m on pariton. Keskileveys on positiivinen täsmälleen silloin, kun m = ab joillakin parittomilla luvuilla a ja b, joille **a ≤ b < 2ˢ⁺¹a**.

Tämä ehto seuraa jakajapareista. Kun d käy läpi luvun m jakajat, parin d ja 2k/d jäsenistä ensimmäinen on pariton ja toinen parillinen. Pienempi jäsen j toteuttaa ehdon j(j+1) ≤ 2k. Pari antaa leveydelle arvon +1, jos d on pienempi jäsen, ja −1, jos se on suurempi. Vaihto d ↦ m/d muuntaa vähennettävät suuret jakajat pieniksi jakajiksi. Erotukseksi jää niiden jakajien d määrä, joille m/2ˢ⁺¹ < d² < 2ˢ⁺¹m. Parin d ja m/d pienemmän jäsenen valinta antaa yllä olevan kertolaskuehdon.

Molemmat ohjelmat käyvät indeksit läpi aukottomasti ja kirjaavat jakson vasta ensimmäisen seuraavan parillisen arvon kohdalla. Lohkon rajalle katkeava jakso yhdistetään seuraavan lohkon alkuun. Näin 14:n jaksossa sisällä olevat 13 alkion osajonot eivät kelpaa 13:n jaksoiksi.

## Riippumattomat tarkistukset

- Molemmat seulat toistivat OEIS:n kaikki 11 julkaistua arvoa ja taulukon kolme seuraavaa arvoa.
- Jakajapariseula merkitsi välillä 1–5 591 723 874 kaikkiaan 1 225 316 347 paritonta kohtaa. Ensimmäinen 14:n jakso oli silloin päättynyt. Yhtään täsmälleen 13:n pituista jaksoa ei ollut esiintynyt.
- Tarkistimme molempien ratkaisevien jaksojen kaikki alkiot ja naapurit kahdella suoralla kaavalla. Esimerkiksi 14:n jaksoa edeltävässä kuviossa on 20 osaa ja seuraavassa 2. Vastaavat luvut 13:n jaksolla ovat 14 ja 8. Jaksojen sisällä jokaisessa kuviossa on pariton määrä osia.

Tarkistuspaketti sisältää lähdekoodin ja ajolokit. Nopean täyden tarkistuksen voi toistaa paketissa PowerShellillä ja reunat Pythonilla.

```powershell
./run.ps1 -Stop 11890646454 -Workers 4 -Verify 100000
python endpoints.py
```

## Lean-tarkistus ja projektin tila

Paketin `A395533.lean` todistaa Left to Solven omilla määritelmillä kummankin täsmäjakson, niiden molemmat reunat sekä keskileveyteen perustuvan seulakaavan. Lean 4.33.1 tarkisti todistukset. Lähde käyttää paketissa olevaa `OMAStatements.S_oeis_a395533`-moduulia ja projektin kiinnittämää Mathlib-versiota. [Projektin alkuperäinen lausuma](https://github.com/lefttosolve2/open-math-agents/blob/1345dc82999787937f99295aaf6fc27ebbc585fd/statements/oeis-a395533.lean)

Lean-tiedoston viimeinen lemma antaa muodollisen kumoamistodistuksen sillä ehdolla, ettei ennen indeksiä 5 591 723 860 ala yhtään tasan 13:n jaksoa. Molemmat seulat tarkistivat ehdon tyhjentävästi. Tämä usean miljardin indeksin poissulku on laskennallinen, ja sen muodollinen todistus Lean-ytimessä on avoinna. Vastaesimerkki ja testattu toistokoodi on kirjattu käyttäjätunnuksella `mikkolaaks0` projektin julkisiin tutkimusmuistiinpanoihin. [Tehtävän tutkimusmuistiinpanot](https://lefttosolve.com/api/desk/board?problem=oeis-a395533&since=638074)
