# Kısıtların ötesi: örgü, orbital sayısı, orbital konumu

Durum (2026-11-27): hepsi sayısal ya da türetim taslağı. Kanıt yok. Değerler iyileştirici çıktısı olduğu yerde T* için üst sınırdır.

## 1. Başka örgüler (aynı konumlu orbitaller)

İndirgenmiş problem her örgüde aynı: κ = (a·P/(π ℓ²)) · min ∫|∂_z(q/p)|², alt sınır 4πP/(a·A_BZ). Yalnız en yakın komşu sıçramada izotropi p'yi tek biçimde sabitler ve q üzerindeki minimum doğrusal en küçük karelerdir, yani bu sınıfta global minimum sayısal olarak kesin bulunur.

| örgü, sıçrama | p | en iyi q | κ (eğim) | alt sınır |
|---|---|---|---|---|
| kare, yalnız en yakın | 2 − cos kx − cos ky | sin kx + i sin ky | 5/3 (5 basamak) | 4/π = 1.2732 |
| kare, en yakın ve köşegen | README'deki | README'deki | 31/48 (kesin integral) | 2/π = 0.6366 |
| üçgen, en yakın | Σ (1 − cos k·a_i) | (2/3) Σ a_i sin k·a_i | 5/6 (10 basamak) | 3√3/(2π) = 0.8270 |

İlk satır Qi Wu Zhang modelidir: h = (ρ sin kx, ρ sin ky, 2 − ρ²/2 − cos kx − cos ky). Üçgen örgüde doğrudan eğri (`tri.py`): T/r, r = 0.26'da 0.663'ten r = 0.011'de 0.806'ya yükseliyor. 5/3 ve 5/6 sayısal tanıma, kesin integral alınmadı.

## 2. Üçüncü orbital (aynı konum)

`nband.py`, erim 1, kare örgü. En iyi iki bantlı model, üçüncü orbital bant tepesinde ayrık dururken gömülür. Oradan başlayan, pertürbe edilmiş dört deneme dört r değerinde (0.05, 0.17, 0.34, 0.59) iki bantlı değere 7 basamak döndü. Üçüncü orbital yerel olarak iyileştirmiyor. Global iddia yok, dört orbital ölçülmedi.

## 3. Orbital konumu

İkinci orbital birinciden δ kadar kaydırılırsa konumu hesaba katan Bloch vektörü ñ(k) = R_z(k·δ) n(k) olur. Spektrum ve Chern sayısı değişmez, T değişir. δ ve 27 sıçrama parametresi birlikte serbest (`offset.py`, `offset_check.py`, `offset_cont.py`):

| r | T, aynı konum | T, kaydırılmış | T/r, kaydırılmış | δ büyüklüğü / √r |
|---|---|---|---|---|
| 0.0028 | 0.0018 (yaklaşık) | 2.6e-6 | 9.28e-4 | 0.7278 |
| 0.0104 | 0.0066 (yaklaşık) | 8.9e-6 | 8.58e-4 | 0.7265 |
| 0.050 | 0.0298 | 3.3e-5 | 6.7e-4 | 0.72 |
| 0.126 | 0.0707 | 6.8e-5 | 5.4e-4 | 0.72 |
| 0.258 | 0.1329 | 1.43e-4 | 5.5e-4 | 0.71 |
| 0.529 | 0.2451 | 6.8e-4 | 1.3e-3 | 0.72 |
| 0.819 | 0.3512 | 0.0144 | 1.8e-2 | 0.70 |

İlk iki satırdaki aynı konum değerleri README tablosundaki T*/r ≈ 0.64'ten hesaplandı, o koşuda ayrıca ölçülmedi. Denetim: T, ñ'nin sonlu fark türevlerinden bağımsız olarak hesaplandı, 2L ve 4L ızgaralarda 10 basamak aynı, |C| = 1.

**Mekanizma.** Türetim ve kanıt durumu [disp_theory.md](disp_theory.md) içinde (İngilizce, dış uzman okumadı). Aynı konumda alt sınırı veren şey, ∂_z(q/p)'nin BZ ortalamasının kutup kalıntısıyla −1/(2π)'ye sabitlenmesiydi: J = 1 + varyans. Orbitaller kaydırılınca eğik uzak alan k·δ ile presesyon yapar, bu fazlalık yoğunluğuna δ sin θ ile orantılı sabit bir terim ekler ve ortalamayı tam götürür. Geriye yalnız varyans kalır:

κ_kaydırılmış = (P/π) · min (J − 1), |δ| sin θ = √(2P r/a) / π (θ uzak alanın ẑ'ye göre eğimi).

Durum:

1. Üst sınır kanıtlı (Teorem D): her eğim için açık bir aile T/r → (P/π)(J − 1) verir. Açık sayılarla: A = 53/81, b = 5/16 için limsup T*/r ≤ 0.000978505.
2. Düzeltme: ilk taslak uzak alanın ekvatora yatmak zorunda olduğunu söylüyordu. Sabitin mertebesinde zorunlu değil, her eğim aynı limiti verir. Ekvator bir sonraki mertebede seçiliyor: parite simetrik modellerde eğimin bedeli tam (|δ|² cos²θ/8π)∫(n₁²+n₂²), yani r² cot²θ log(1/r) mertebesinde.
3. Alt sınır koşullu (Önerme L): δ → 0 ve (H) varsayımı altında liminf T/r ≥ (P/π)(J − 1). δ sıfıra gitmeyen diziler açık.
4. İndirgenmiş integral kapalı formda: J(A, b)/π, A'nın rasyonel fonksiyonları ve arctan(√(2A−1))/√(2A−1) cinsinden. s ≠ 0 için J sonsuz (logaritmik ıraksama, Lemma 2), yani üç parametreli problem tek değişkenli. Minimum A* = 0.654693270624, b* = 0.311312049378, κ = 0.000972704997, |δ| sin θ/√r → 0.728474. A* aşkın bir denklemin kökü, cebirsel bağıntı bulunamadı.
5. Sayısal kalan: tek değişkenli κ(A) fonksiyonunun global minimumunun A* olduğu (taramada tek yerel minimum).
6. T*/r limite alttan yaklaşıyor: r = 0.0028, 0.001, 0.0003'te 9.284e-4, 9.530e-4, 9.653e-4.

Bağımsız denetim (`verify_disp.py`, Fable'ın betiklerini kullanmıyor): kapalı form ile doğrudan karesel integral 1e-7 içinde aynı, ∫∂_z(q/p) = −2π, açık aile 90 ve 60 derecede disp_theory.md tablosundaki T/r değerlerini yüzde 0.4 içinde veriyor.

`kappa_disp_scan.py` ve `kappa_scan.py` içindeki (s₁, s₂) taraması ıraksak bir integrali sonlu ızgarada hesaplıyor. s = 0'daki minimum doğru, s yönündeki eğrilik ızgara yapıntısı.

**Üç bağımsız sınama.**

1. Kayıtlı en iyi modellerde n'nin ẑ'ye göre kutup açısının ortancası 90 derece: uzak alan ekvatorda (ikinci mertebe etkisi, yukarıdaki madde 2).
2. |δ|/√r: öngörü 0.7284, ölçüm r küçüldükçe 0.7258, 0.7265, 0.7270, 0.7275, 0.7278.
3. T/r: öngörü 9.73e-4. Ölçüm r = 0.016'dan 0.0028'e 8.19, 8.58, 8.88, 9.11, 9.28e-4, tekdüze yükseliyor. Farkların oranından kaba dışdeğerleme 9.8e-4. Yüzde 1 içinde tutarlı, yakınsama kesin gösterilmedi.

**Yarım hücre kaydırması.** δ = (0.5, 0.5) sabit tutulursa (dama tahtası geometrisi) en iyi T: r = 0.26'da 0.0029, r = 0.52'de 0.0033, r = 0.82'de 0.0177. Yani bilinen iki alt örgülü geometri aynı konuma göre zaten 50 ile 75 kat iyi; δ'yı ayarlamak r = 0.26'da 20 kat, r = 0.52'de 5 kat daha kazandırıyor, r = 0.82'de fark kalmıyor.

**Okunuşu ve neyin yeni olabileceği.** 31/48, 5/3, 5/6 ve 2/(πd²) aynı konumlu orbitallerin yasası (aynı atomdaki farklı orbitaller ya da spin, Qi Wu Zhang tipi modeller). Kaydırılmış orbitalli kısa erimli modellerin ideale yakın bantlar verdiği yeni değil: akılı örgü modelleri (Hofstadter, Kapit Mueller) ve dama tahtası tipi modeller manyetik ya da iki alt örgülü hücrede farklı konumlu orbitaller içerir. Yeni olma adayları şunlar: (1) aynı konum sabitleri ve alt sınır, (2) alt sınırın tamamının kaydırmanın yok ettiği ortalama teriminden geldiği, (3) en iyi kaydırmanın |δ| = √(2P r/a)/π yasası ve kalan eğim 0.00097. Kapit Mueller ve dama tahtası karşılaştırması Bölüm 3b'de (`checkerboard.py`: dama tahtası modeli de erim 1 sınıfında, δ = (0.5, 0.5); aynı konum sayılırsa T 0.6 ile 0.7, fiziksel konumla 0.006 ile 0.04).

## 3b. Bilinen modelle karşılaştırma: Kapit Mueller, akı 1/2

`km.py`. Akı 1/2'de manyetik hücre iki siteli, yani iki bantlı ve kaydırılmış orbitalli bir model; √2 × √2 hücrede tam olarak δ = (0.5, 0.5) durumu. Kareuzaklığı 2'ye kadar olan sıçramalar buradaki erim 1 sınıfının içinde.

| model | r | T |
|---|---|---|
| Kapit Mueller, tam erim | 0.707 | 0 (1e-16) |
| Kapit Mueller, kareuzaklık ≤ 13 | 0.707 | 1.5e-10 |
| Kapit Mueller, kareuzaklık ≤ 5 | 0.706 | 2.7e-5 |
| Kapit Mueller, en yakın ve ikinci komşu | 0.645 | 6.4e-3 |
| dama tahtası (Sun ve ark. 2011), φ = π/4, t2 = t1/(2+√2) | 0.414 | 4.1e-2 |
| dama tahtası, φ = π/4, t2 = 0.432 t1 (ailenin en iyisi) | 0.610 | 5.7e-3 |
| bu çalışma, erim 1, δ = (0.5, 0.5) sabit | 0.659 | 3.7e-3 |
| bu çalışma, erim 1, δ serbest (0.435, 0.435) | 0.659 | 2.1e-3 |
| bu çalışma, erim 1, δ = (0.5, 0.5) sabit | 0.719 | 6.4e-3 |
| bu çalışma, erim 1, δ serbest (0.447, 0.447) | 0.716 | 4.8e-3 |

Okunuşu:

1. Dış doğrulama: tam erimli modelde T = 0 ve C = 1 çıkıyor. Kullanılan konum kuralı (ñ = R_z(k·δ) n, fiziksel konumlu Bloch Hamiltoniyeni) bilinen bir sonucu yeniden üretiyor.
2. Tutarlılık: aynı sınıfta bizim eniyimiz kesilmiş Kapit Mueller'den iyi (aynı T'de daha büyük r, ya da benzer r'de 1.8 kat küçük T). Tersi çıksaydı iyileştiricimiz global değil demekti. Altı başlangıcın en iyi üçü aynı değere indi.
3. Kazancın boyutu: büyük r'de Kapit Mueller zaten iyi bir tasarım, bizim kazancımız 2 ile 3 kat. Bin katlık fark aynı konumlu modellere göre ve küçük r'de. Kapit Mueller'e göre yeni olan şey rakam değil, yasa: T*(r) eğrisi, |δ| ∝ √r ve aynı konumdaki alt sınırın kaynağı.
4. Erim artınca Kapit Mueller çok hızlı iyileşiyor (kareuzaklık 5'te 2.7e-5). Kaydırılmış durumda erim bağımlılığı bizde ölçülmedi.

## 3c. Kaydırılmış orbitalde erim 2 (2026-11-27, sayısal)

1. Sağlam olan: açık bir erim 2 modeli T = 5.6e-8, r = 0.038 veriyor (`twoband_disp.py`, 75 parametre, `out_twoband_disp_d2_rho0.2.npy`; `verify_disp2.py` ile FFT türevli bağımsız ölçüm, N = 512, 1024, 2048 aynı). Dolayısıyla r₀ ≤ 0.038 için T*(r₀) ≤ 5.6e-8. Aynı r'de erim 1 kaydırılmış yaklaşık 4e-5, aynı konum erim 2 yaklaşık 6e-3.
2. Eğri değil: daha küçük r'deki satırlar (1.5e-7, 2.3e-7, 2.5e-7) daha büyük T veriyor, yani yakınsamamış koşular (durum 9). T*(r₀) r₀ ile azalmayan olduğundan onların yerine 1. maddedeki sınır geçerli. Eğri için aşağı doğru süreklilik koşusu gerekir, yapılmadı.
3. İndirgenmiş problem (`disp_range.py`): C4 simetrik p ve tek q, ikisi erim 2, (max p/π)(J − 1) = 4.3e-10, J − 1 = 4.8e-10 (on başlangıç aynı nokta, L = 256 ile 768 aynı). Erim 1'de J − 1 = 1.2e-3. Bu, T*'ın eğimi değil: aynı ailede doğrudan hesap T = 0.0164 ρ⁴ veriyor ve aynı ρ⁴ katsayısı (0.016) erim 1 ailesinde de var, yani o terim ansatzın, erimin değil. Doğrusal terim ancak r < 1e-9'da görünür. Serbest eniyi aileyi r = 0.038'de on bin kat geçiyor.
4. Erim 1 serbest koşusu (27 parametre): T/r = 8.80e-4, 9.18e-4, 9.40e-4 (durum 9) ve 9.72e-4 (durum 0, ızgara sınırında), r = 0.0077, 0.0038, 0.0019, 0.00047. 9.727e-4 ile tutarlı üst sınırlar.
5. Limit nesnesi (`lll_test.py`, sayısal doğrulama): J = 1 alanı torustaki en düşük Landau düzeyi yoğunluğudur, p∞(k) = Σ (−1)^{rs+r+s} e^{−π(r²+s²)/2} e^{i(r kx + s ky)} (sabit çarpana kadar), q∞ = 2∂_z̄ p∞. Denetlenenler: p∞(0) = 0 (1e-16), başka yerde pozitif, Δ ln p∞ = −1/π (8 basamak), Hess = I normalleştirmesinde max p∞ = 2.871. Katsayılar hücre biriminde e^{−π|R|²/2}, yani akı 1/2'deki Kapit Mueller sıçramaları: limit nesnesi bilinen bir model, yeni değil. p∞'u erim d'de kesip q'yu en küçük karelerle seçmek J − 1 = 2.3e-3 (d = 1), 4.3e-9 (d = 2), 1e-17 mertebesi (d = 3, çift duyarlık tabanı) veriyor; eniyilenmiş değerler 1.2e-3 ve 4.8e-10. Düşüş atılan ilk katsayının karesi e^{−π(d+1)²} ile aynı biçimde. Yani kaydırılmış orbitalde erimle düşüş Kapit Mueller'in Gauss kuyruğunun sonucu. Kanıtlanmadı, ama kanıt yolu açık: kesme hatası için ağırlıklı L² tahmini.

Aynı konum için yan sonuç (`joint_lp.py`): bu erim 2 çiftini (J − 1 = 4.8e-10) en iyi pozitif çarpanla (doğrusal program) birleştirmek max(s·p) ≈ 2/(d − 1)² veriyor (d = 8'de 0.04102), yani d² κ_d ≤ (2/π)(d/(d − 1))². Bu 31/48'i d ≥ 140'ta geçer (Teorem 4'teki 183 yerine). Küçük d'de 31/(48 d²)'den iyi bir sınır bulunamadı: p₀ = 1 − c Bernstein sınırını tam doyuran tek bilinen seçim.

## 4. Bal peteği (Haldane tipi)

Burada kaydırma örgü tarafından sabitlenmiştir, ayarlanamaz. `honey.py`: kabarcık ailesinde indirgenmiş integral logaritmik ıraksıyor (K noktasındaki üçgensel bükülme hiçbir parametreyle götürülemiyor). `honey_opt.py`, 13 parametre serbest, süreklilik koşusu: T/r, r = 0.04'te 0.58'den r = 0.001'de 1.43'e büyüyor, her 0.6 çarpanında yaklaşık 0.13. Yani küçük r'de sonlu eğim yok. Büyük r tarafında (`honey_up.py`) T/r düşüyor: r = 0.32'de T = 0.063. Bin katlık kazanç burada yok. Bunlar tek başlangıçtan süreklilik koşuları, global değil. Küçük r koşusunda dördüncü adım kısıtı sağlamadı ve derece +1'den −1'e geçti: ilk üç satır ile sonraki dört satır farklı dallar, logaritmik büyüme iki dalda ayrı ayrı görülüyor, tek bir eğri değil.

Çözüldü (2026-11-27): 1408.0843'ün ⟨T⟩'si boyutsuz değil, bizim T'nin (A_BZ/2π) = 7.255 katı (|a| = 1 altıgen hücre). 0.46705/7.255 = 0.0644, aşağıdaki 0.066 ile uyumlu (parametre farkı: onlarınki t1 = t2 = 1, φ = 0.225). İşçi Denk. 11'den yeniden hesaplayıp makalenin üç değerini üretti. Eski not:

Dış denetim denemesi: Haldane modeli (t1 = 1, M = 0, cos φ = t1/(4 t2) = 3√(3/43)) için T, fiziksel konumlarla 0.066, iki orbital aynı noktada sayılırsa 0.571. Literatürde anılan 0.467 (1408.0843) ikisiyle de tutmuyor; o makalenin parametreleri ve tanımı elimde yok. Yerleşim kuralının dış doğrulaması Bölüm 3b'deki Kapit Mueller sınamasıyla yapıldı; 0.467 uyuşmazlığı açık.

## 5. Önceki çalışma

İki hedefli tarama (toplam yaklaşık 32 arama). Aynı konum için 31/48, 2/(πd²) ya da doğrusal T ve aralık ilişkisi bulunamadı. Kaydırılmış orbitaller için erim 1'de 1e-4 mertebesinde T değeri, en iyi kaydırma için ölçekleme yasası ya da ortalama ve varyans ayrımı bulunamadı. En yakın iki makalenin tam metni kısmen okundu:

1. arXiv 2607.20624 (Zhao, Ge, Ryu, Yu): tam ideal C = 1 bant ancak farklı konumlu orbitallerle ve üstel sönümlü sıçramayla kurulabiliyor; sonlu erimde tam ideal bant hiçbir konumda yok. Kesme sayıları, ideale yakınlık ölçüsü ya da en iyi kaydırma yok. Buradaki sonuç onun nicel karşılığı sayılabilir.
2. arXiv 2607.21581 (Wang, Raca, Simon): model bir uzay simetrisine sahipse tr g'yi en aza indiren yerleşim de o simetriye uyar. Buradaki en iyi modellerde sıçramalar da serbest olduğundan model C4 simetrik değil, çelişki görünmüyor, ama ayrıca denetlenmedi.

Üçüncü tarama (2026-11-27, 14 arama, yalnız özet düzeyinde): erim yasası (κ_d ile 1/d² ölçeklemesi) ve h'yi pozitif bir skaler trigonometrik polinomla çarpma fikri (Chebyshev, Bernstein) için önceki bir ifade bulunamadı. En yakınlar: arXiv 1311.4956 (tam düz, C ≠ 0 ve yerel sıçrama bir arada olamaz, nitel), arXiv 2609.31437 (sonlu erimde en büyük Chern sayısı için sınır, iz koşulu yok), arXiv 2405.09627 (iz koşulu ihlalini sıçrama parametreleriyle sayısal tarıyor, okunmadı). Tam metin okunmadı, atıf zincirleri taranmadı.

Dördüncü tarama (2026-11-27, tam metin, PDF metne çevrilerek; üç Sonnet işçisi, bazı makaleler satır satır değil hedefli aramayla okundu): 2405.09627, 1703.08006, 1311.4956, 2607.20624, 2609.31437, 2107.09039, 2105.14672, 1511.03295, 2107.06902, 1209.3861. Hiçbirinde doğrusal T ve r yasası, κ_d ya da 1/d² ölçeklemesi, pozitif skaler çarpan ya da en iyi kaydırma ölçeği yok. Bilinen ve atıf verilmesi gerekenler: T = 0'ın sonlu erimde imkansızlığı (2607.20624 Bölüm IV, her yerleşim için), T ≥ 0 ve C = 1'de sınıra ulaşılamaması (1209.3861, yazarlar gerçek alt sınırı açık soru olarak bırakıyor), düzlük oranının kesme erimiyle üstel büyümesi (1511.03295 Denk. 5, 1703.08006 Denk. 45, 2105.14672; üçü de iz koşulu ihlalini değil bant düzlüğünü ölçüyor), geometrinin yerleşime bağlı olduğu (2107.06902, 2607.20624; eniyileme yok). 1311.4956 ve 2107.09039'un atıf listeleri (129 ve 91 makale) başlık düzeyinde tarandı, altı aday özeti okundu, yeni yakın sonuç çıkmadı; en yakını 2609.02199 (Hopf yalıtkanında tam düzlüğün yerellik bedeli, üç boyut, nitel).

Matematik tarafı (2026-11-27, math.AP ve math.DG, bir Sonnet işçisi; altı makale kısmen tam metin, altısı özet): koşulsuz alt sınırın yapı taşı olan "fazlalık ≥ c · (kabarcık ölçeği)²" torus için biliniyor: Rupflin ve Woodward, arXiv 2603.25361, Teorem 1.1, her derece 1 harita için, sabit açık değil ve yöntem farklı (akış ve Łojasiewicz). Model ailesindeki baş katsayı da biliniyor (Sharp 2402.02875, Roberts 2602.10913): düz torusta bizim normalleştirmemizle T ≈ s²/(2π), yani Teorem U'daki 1/(2π) keskin; normalleştirme eşleşmesi işçi tarafından tam doğrulanmadı. Bulunamayanlar: açık sabitli alt sınır, Stokes ve Cauchy Schwarz kanıtı, trigonometrik polinom kısıtı, min|h|/max|h| oranı ya da Bernstein ile birleşim. Yani yeni olma adayı kabarcık tahmini değil, onun erim ve aralık oranıyla birleşip 2/(πd²) ile 31/(48d²) vermesi. Makalede Rupflin ve Woodward'a nitel ölçekleme, Sharp ve Roberts'a keskin katsayı için atıf verilmeli.

Beşinci tarama (2026-11-27, yedi işçi). Bilinen çıktı: Lemma 0 (iz toplamının δ'da karesel olması ve en iyi δ'nın doğrusal sistemden gelmesi) literatürde var, süperakışkan ağırlığı bağlamında: Tam ve Peotta arXiv 2308.10780 Denk. 89 ile 90, Huhtinen ve ark. 2203.11133 Denk. 35; ideallik için konum eniyilemesi sabit modellerde Okuma 2405.11796. Bunlara atıf verilecek, Lemma 0 yeni değil. Bulunamayanlar: sıçramalarla konumun birlikte eniyilenmesi, yüzlerce katlık kazanç, √r yasası, pozitif polinom çarpanı ve Bernstein doygunluğu (en yakın: Udagawa ve Bergholtz 1407.0329, düzlük oranı için 1/d_c² sayısal uyumu), açık sabitli torus alt sınırı, 31π/96 integrali, polinom haritalarda derece inişi. 2607.20624, 2607.08702, 2607.21581'e atıf yapan on bir makalede nicel yasa yok. Sabitlerin (31/48, 0.000972705, 0.654693, 0.728474) web aramasında izi yok.

Altıncı tarama (2026-11-27, 36 dilim: 23 Sonnet, 13 Haiku, 470 arama, orta veya yüksek tehdit görülen her isabet ayrı bir Sonnet işçisince yeniden okundu). C1 ile C9'un (doğrusal yasa ve sabitler, erim yasası, a*(S), pozitif çarpan, kaydırma yasası, orta bant karesel yasası, bal peteği logaritması, C = 2 sabiti, bant sınırlı kabarcık) hiçbiri bulunamadı. Doğrulamada yüksek tehdit kalmadı. Haziran ile Kasım 2026 arası dört kategori tarandı (mes-hall listesi taştı, tam değil). Atıf verilecek yeni komşular:
1. Shiga ve Fukui 2608.19770 (ayrıca Fukui 2511.07855): gradyan akışıyla ideale yakın kısa erimli modeller ve sonlu boyutlu izdüşümlerde Bogomolny doygunluğu ile düzgün Berry eğriliğinin birlikte olamayacağı (nitel). İki doğrulayıcı tam metin okudu: T ile aralık ya da erim arasında nicel bağ yok. En sık çıkan komşu, mutlaka atıf.
2. Jackson, Bauer, Roy 1504.07185: en yakın komşulu Hofstadter'de ⟨T⟩ ≈ π²φ²/48 (işçi özetinden, ilk elden okunmadı). Kaydırılmış orbital bölümünde karşılaştırılmalı.
3. Onishi ve Fu 2306.00078: aralığı kuantum ağırlığıyla yukarıdan sınırlıyor, bant genişliği ve erim yok. Bizim sonuç bunun sonlu erimli örgü tarafı gibi okunabilir.
4. Wang ve Braunstein 2610.24877 (süperakışkan sertliği ve vorteksleşebilirlik sapması, farklı T tanımı), Telle ve Lange 2608.07684 (gömme uydurma, sıçramalar sabit), Hashimoto, Mera, Ozawa 2512.17150 (torus'tan CP^n'e harmonik harita katılığı), Haldane 1806.00876 (periyodik zeta ζ − (π/A) z̄, Denk. 12), Dong ve Mueller 1910.08429.
5. Matematik: Roberts 2602.10913 Lemma 3.1 ilk elden okundu (sayfa görüntüsünden). Yarım Dirichlet enerjisi, birim alanlı düz torus, λ ters kabarcık yarıçapı: E − 4π = 8π²/λ². Bizim yazım (λ yarıçapsa 8π²λ²/Alan) doğru. Açılımın kaynağı Malchiodi, Rupflin, Sharp (Amer. J. Math 146, 2024), listemizde yoktu, atıf verilmeli. Çok değişkenli Bernstein (Ganzburg 1901.04400, 2212.12480) ve Delsarte tipi LP dualitesi (2603.11792, math/0302193) a*(S) için yöntem atfı; a*(S)'nin kendisi bulunamadı.
Literatürde açıkça bırakılan ve bizim sonuçların doldurduğu yerler: 2607.20624 nicel bir oran vermiyor, Shiga ve Fukui akışın sabit noktasını nicelemiyor, Shavit ve Oreg (2405.09627) ideallikten sapmanın yalnız sayısal kanıtı olduğunu söylüyor, Cano ve Wang derlemesi (2606.05496 Bölüm 6) geometri ile kararlılık arasında ölçüt istiyor. Sınırlar: çoğu dilim özet düzeyinde, PDF okumaları çoğunlukla özetleyen bir araçtan geçti; 1408.0843 ve 1703.08006'nın son yaklaşık 17 bin karakteri (ekler) okunmadı. Kalan üçü 2026-11-28'de üç Sonnet işçisince okundu (çoğu yer özetleyen araçtan, 2611.23409'un son 19 sayfası sayfa görüntüsünden), hiçbiri tehdit değil:
1. 2611.23409 (Zhao, Chang, Azam, Yu): kaydırılmış iki orbital (δ = a2/2), sonsuz erimli Gauss sıçrama, alt bant tam düz ve tam ideal; sıçramanın sonlu erimde olmadığını 2607.20624'e dayandırıyor. Sonlu erimde T, r ya da eğim yok. Yalnız ED kodunda 6√Ω yarıçapında kesiyorlar ve E₋ makine duyarlığında sıfır kalıyor (kuyruk yaklaşık e^(−18π) ≈ 1e-25). Bizim için anlamı: kaydırılmış orbitalde T erimle çok hızlı (Gauss tipi) düşüyor olmalı; erim 2'deki 5.6e-8 bununla tutarlı. Kaydırılmış erim yasası yazılırsa bu makaleye atıf ve karşılaştırma gerekir.
2. 2608.24013 (Ding ve ark.): dört bantlı merkezli kagome, yalnız en alt bant, t2 taramasında iz sapması ve düzlük oranı farklı noktada en iyi. Sayı ve ölçekleme yok (grafikler okunamadı).
3. 2606.07323 (Sarkar, Zhang, Sun): keyfi büyük aralık artışı çok parçacıklı aralık için, T = 0 ve izdüşümlü kuram varsayımıyla; dipnot 3'e göre tek parçacık aralığı yaklaşımı sınırlıyor. Fiziksel okumamızla çelişmiyor, ama makalede Δ/W'nin tek parçacık aralığı olduğu açıkça yazılmalı.
4. 1504.07185 Denk. 40 bu kez kaynaktan alındı: ⟨T⟩ = 2⟨g_xx⟩ − 1 ∼ π²/(48N²) + π³/(32N³) + …, en yakın komşulu Hofstadter, φ = 1/N. Tek model için akı bağımlılığı, sabit aralıkta minimum değil. 2π normalleştirmesi bizimkiyle eşleşmesi işçinin çıkarımı, denetlenmedi.

Eksikler: tarama Kapit Mueller modelini hücre başına tek site diye eledi, bu yanlış (manyetik hücrede birden çok site var). 1408.0843 daha önce okundu ama kaydırılmış orbitalli modellerin T değerleri için tabloları yeniden taranmadı; 1703.08006'nın tabloları okunmadı. "Bulunamadı", "yok" demek değil.

## Açık kalanlar

0. Aynı konumda alt sınır 2/(πd²) artık koşulsuz (proof_unconditional.md). Kaydırılmış durum o kanıtın kapsamında değil.
1. κ_kaydırılmış için koşulsuz alt sınır (δ sıfıra gitmeyen diziler dahil) ve κ(A)'nın global minimumunun kanıtı.
2. Kaydırılmış durumda erim bağımlılığı. Erim 2 için kanıtlı üst sınır 1.957e-4 (proof.md Bölüm 4b, pozitif çarpan s = cos²(kx/2)cos²(ky/2), A = 0.6561). Bu yalnız aralık oranını iyileştiriyor, varyansı değil. Bu sınır artık gevşek: Bölüm 3c'deki açık model r = 0.038'de T = 5.6e-8 veriyor (bu sınırın verdiği 7e-6'ya karşı). Erimle düşüşün yasası açık.
3. Üç ve daha çok orbital, orbital konumları serbestken.
4. Bal peteğinde global arama ve üçüncü komşu sıçramanın logaritmayı giderip gidermediği.
