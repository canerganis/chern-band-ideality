# Üç bant: orta bant doğrusal yasayı kırar

Tarih: 2026-11-27. Bağımsız bir uzman okumadı. Güncelleme: Bölüm 2, 3 ve 3b'deki iddialar artık kanıtlı, [proof_three_band.md](proof_three_band.md) (bir Fable ajanı yazdı; Teorem 1'i ben satır satır okudum, kalanının hakem okuması sürüyor). Aşağıdaki [SAYISAL] ve [TASLAK] etiketleri o dosyadaki teoremlerle değişti: aralık her 0 < ρ ≤ ρ₁ = 2μ/((κ+3)μ² + c_κ) için tam ρ ve yalnız k = 0'da; |C| = 1; T/ρ² → c(μ, κ) tam limit; H + m·1'de bant genişliği ≤ C ρ², alt dolaylı aralık tam ρ. Yakınsama hızı ρ² log(1/ρ) mertebesinde (sayısal). Etiketler: [KANITLI], [SAYISAL], [TASLAK] (yazıldı, hakem okumadı), [SANI].

## 1. Sonuç

İki bantta (aynı konumlu orbitaller) T ≥ (2/(π d²))·Δ/W_tot kanıtlı (proof_unconditional.md). Üç orbitalde, yalnız en yakın komşu sıçramayla, spektrumun ortasındaki Chern bandı için

T ≈ 16,3 · (Δ/W)²

veren açık bir aile var [SAYISAL, formül üç basamak doğrulandı]. Yani üs 1'den 2'ye çıkıyor. r = Δ/W = 0,0058'de T/r = 0,095; iki bantta aynı erimde alt sınır 4/π = 1,27 (yalnız en yakın komşu) ve 2/π = 0,64 (köşegen dahil). Kesişme r ≈ 0,04: daha büyük r'de bu aile iki banttan kötüdür (r = 0,1'de T ≈ 0,16).

Fark bant sayısından değil bandın spektrumdaki yerinden geliyor: T her iki durumda kabarcık boyu λ'nın karesiyle ölçeklenir. İki bantta aralık λ² ile, orta bantta λ ile kapanır.

## 2. Model

H(k) = [[m, 0, −q̄], [0, −m, ρ], [−q, ρ, −κm]], q = sin kx + i sin ky, m = μ(2 − cos kx − cos ky).

1. k = 0 çevresinde m = O(|k|²) ihmal edilir ve orta bandın özvektörü tam olarak (ρ, q, 0)'dır: z = kx + i ky'de holomorf, boyu ρ olan bir kabarcık. Özdeğerler −√(ρ²+|q|²), 0, +√(ρ²+|q|²). Aralık tam ρ [KANITLI: 3×3 doğrudan].
2. Uzakta m terimi üç düzeyi ayırır (κ > 1 için sıra −κm, −m, +m) ve orta bant e₂'ye gider. Chern sayısı +1 [SAYISAL, her satırda].
3. Polinom spinörlü tam düz bant (H = [[0, w†],[w, c]]) her zaman C = 0 verir. m terimi bunu kırmak için gerekli.

## 3. Katsayı

T/ρ² → c(μ, κ) = (2/π) ∫_{T²} (|∂_z̄ a|² + |∂_z̄ b|²) d²k + μ²/6,

a = q̄/D, b = 2m/D, D = |q|² + 2(κ−1)m².

Koşullar: μ > 0, κ > 1 (κ = 1'de D üç noktada sıfırlanır), W toplam spektral genişlik, T = (2/π)∫‖(1−P)∂_z̄u‖² d²k (C = +1 yönlenmesinde (1/2π)∫tr g − 1 ile aynı).

Türetme [TASLAK]: uzak alanda orta bant e₂ + ρ(a e₁ + b e₃) + O(ρ²) (birinci mertebe pertürbasyon), fazlalık (2/π)∫|∂_z̄ w|², w = ρ(a, b). Çekirdekte (x = z/ρ) normlanmamış özvektör (1, x, ρμ x|x|²/(1+|x|²)) + O(ρ²); katkısı (2/π)ρ²μ² ∫|x|⁴/(1+|x|²)⁵ d²x = ρ²μ²/6 (paydadaki bir kuvvet normdan gelir).

Kanıt için eksikler (agy hakem okuması, 2026-11-27): (i) Rρ ≤ |k| ≤ δ boyun bölgesinde düzgün kestirim, (ii) C = +1'in ve aralığın global olarak ρ(1 + O(ρ²)) olduğunun kanıtı (şu an sayısal), (iii) ρ = 0'da H'nin k ≠ 0'da aralıklı olduğunun kanıtı.

Sınama [SAYISAL] (`three_band.py`, ızgara 2048 ve 4096, Richardson; hata saf dk²):

| μ, κ | ρ | r = Δ/W | T/ρ² | formül | T/r | T/r² |
|---|---|---|---|---|---|---|
| 0,3, 4 | 0,10 | 0,01662 | 0,4470 | 0,4512 | 0,269 | 16,18 |
| 0,3, 4 | 0,07 | 0,01164 | 0,4490 | | 0,189 | 16,24 |
| 0,3, 4 | 0,05 | 0,00831 | 0,4499 | | 0,135 | 16,27 |
| 0,3, 4 | 0,035 | 0,00582 | 0,4501 | | 0,095 | 16,28 |
| 1, 2 | 0,035 | 0,00292 | 0,714 | 0,7267 | | |

c·W² taramasında (`three_band_coeff.py`) en küçük değer μ = 0,3, κ = 4'te 16,3. Yalnız iki parametre tarandı; q ve m'nin biçimi serbest bırakılmadı, sabit küçülebilir.

Serbest iyileştirme [SAYISAL] (`nband_mid.py`, üç bant, kutu erim 1, 81 parametre, yukarıdaki aileden başlar, Adam 3000 adım, yakınsamadı): r = 0,0220'de T = 3,34e-3, T/r = 0,151, T/r² = 6,87, C = +1 (ızgara 1024 ve 2048, Richardson). 5000 adım daha (ikinci aşama, yine yakınsamadı): r = 0,0220'de T = 2,23e-3, T/r = 0,101, T/r² = 4,59. Üçüncü aşama (8000 adım, hâlâ yavaşça düşüyor): r = 0,02205'te T = 1,98e-3, T/r = 0,090, T/r² = 4,07 (`out_nband_mid_stage3.txt`). Yani sabit 16,3'ten en az 4,1'e iner; aynı r'de iki bant alt sınırının (0,64) yedi kat altında. Kanıtlı taban 2/π = 0,64 (proof_rigidity.md, r → 0 limiti için). Bu tek bir r'deki değerdir, r → 0 limiti değil. Kayıt: `out_nband_mid_stage1.npy`, `out_nband_mid_stage2.npy`, `out_nband_mid_r0.022.npy`.

## 3b. Aynı modelde düz bant [SAYISAL]

H′ = H + m(k)·1 özvektörleri, T'yi, C'yi ve doğrudan aralığı değiştirmez, erimi de artırmaz. Orta bandın enerjisi −m + O(ρ²)'den O(ρ²)'ye iner. μ = 0,3, κ = 4, ızgara 600:

| ρ | bant genişliği | dolaylı aralık | aralık / genişlik | T (Bölüm 3) |
|---|---|---|---|---|
| 0,20 | 0,0220 | 0,178 | 8,1 | 0,018 |
| 0,10 | 0,0055 | 0,0945 | 17,1 | 0,0045 |
| 0,05 | 0,0014 | 0,0486 | 35,0 | 0,0011 |

Genişlik ≈ 0,555ρ², aralık ≈ ρ, T ≈ 0,45ρ². Yani ρ → 0'da bant hem düzleşir hem idealleşir; bedeli aralığın sıçrama ölçeğine oranının (ρ/6) küçülmesidir. Üç orbital, yalnız en yakın komşu, aynı konum.

## 4. Uç bantlar neden yapamaz [TASLAK]

İddia: N orbital aynı konumda, sıçrama erimi sabit d, |C| = 1, W toplam spektral genişlik. En alt (ya da en üst) bant için, T → 0 olan bir dizide λ = 1/max|∇P| ise Δ/(Wλ) → 0. Sabit erim koşulu zorunlu: erim serbestse H = −P karşı örnektir (Δ = W = 1, λ → 0).

Taslak. Δ ≥ cWλ kalsaydı, λ ölçeğinde büyütme limiti bir doğrusal Hermit kalemin A + xB₁ + yB₂ en alt özdoğrusu olurdu, aralıklı ve (T → 0 nedeniyle) z'de holomorf, sabit değil. Holomorf yükseltme v(z) için Mv = Ev'ye ∂_z̄ uygulanır: (B₁ + iB₂)v/2 = (∂_z̄E)v. Sabit bir matrisin özdeğerleri sonlu sayıda, v süreklidir, öyleyse ∂_z̄E sabit ve E doğrusaldır. M − E her x'te yarı kesin pozitif bir doğrusal kalemdir, dolayısıyla sabittir, çekirdeği de sabittir. Çelişki.

Orta bantta son adım çalışmaz (M − E belirsizdir) ve Bölüm 2 bunun gerçekten olduğunu gösterir.

Taslağı kanıta çevirmek için gerekenler (agy hakem okuması; kalem adımının kendisini doğru buldu): (i) λ → 0'ın kanıtı: λ sınırlı kalırsa sonlu boyutlu kompaktlık aralıklı ve T = 0 olan bir limit verir, |C| = 1'de bu imkansızdır çünkü torustan CP^{N−1}'e derece 1 holomorf harita yoktur; (ii) N ≥ 3'te uzak düzeyler λ ölçeğinde sonsuza gider, kalem ancak düşük enerjili alt uzaya Schur tümleyeniyle indirgenince yakınsar, bu alt uzayın boyutu en az 2'dir; (iii) izdüşümlerin C¹ yakınsaması (Riesz izdüşümü) ve yerel holomorf yükseltmenin varlığı; (iv) C = −1 için eşlenik yönlenme.

Tek sayısal nokta [SAYISAL, zayıf]: üç bantlı, kutu erim 1, 81 parametreli serbest iyileştirme (`nband_opt.py 0 0.03`, iki bant en iyisinden başlar, Adam 4000 adım, tam yakınsamadı) en alt bant için r = 0.0299'da T/r = 0.61 verdi (ızgara 256 ve 512, Richardson). İki bant eğrisi aynı r'de yaklaşık 0.615. Yani en alt bantta üçüncü orbital belirgin kazanç getirmedi. Tek başlangıç, tek r; daha iyisinin olmadığını göstermez. İkinci sınama (2026-11-28, `nband_low.py`, dördüncü mertebe metrik kestirimi, Adam 6000 adım, ızgara 512 ve 1024'te yeniden ölçüm): r = 0,0301'de T/r = 0,609, r = 0,0126'da T/r = 0,641 (ikincisi gürültülü, yakınsamadı). İki bant eğrisi aynı yerlerde yaklaşık 0,615 ve 0,63. Yani en alt bantta T/r, r küçülürken düşmüyor ve iki bant değerinden ayırt edilemiyor: uç bantta doğrusal yasayla ve aynı sabitle uyumlu. Yerel iyileştirme, iki bant en iyisinden başlıyor; küresel minimum olduğunu göstermez.

## 5. Alt sınırlar ve açık olanlar

[proof_nband.md](proof_nband.md) (2026-11-27, bir Fable ajanı yazdı, ben bir kez okudum, agy üzerinden Gemini 4 Neon hakem olarak okudu: ölümcül bulgu yok, iki onarılabilir boşluk ve beş küçük nokta yamandı). r = Δ/W, Λ² = max tr g, |C| = 1, erim d, her N:

1. Her bant için T ≥ 2c₀ r²/(d² log(πe d²/r²)), c₀ mutlak sabit, hesaplanmadı (Sonuç A1). Yani r²'nin altına en çok bir logaritma kadar inilebilir. Arkasındaki tam eşitsizlik: T ≥ λ₀/Λ², λ₀ Berry bağlantısının manyetik Schrödinger işlemcisinin (potansiyel olarak Berry eğriliğiyle) taban enerjisi (Teorem A0).
2. Kabarcık aralık ölçeğindeyse (yarıçapı K·r olan bir disk π enerji taşıyorsa) T ≥ c(N, d, K) r², logaritmasız (Teorem C). Bölüm 2'deki aile bu sınıfta, yani orta bantta üs 2 en iyisidir.
3. Uç bantlar: T → 0 iken r·Λ → 0 (Teorem D, Bölüm 4'teki taslağın tam kanıtı). Sonuç: uç bantta T·log(1/r)/r² → ∞ ve aralık ölçeğinde kabarcık olamaz. N = 3'te bir afin kalemin holomorf kabarcık bandı her zaman orta banttır.

Açık:

1. Logaritmasız sınır artık yazılı: [proof_rigidity.md](proof_rigidity.md), T ≥ c_N λ_π², dolayısıyla T ≥ 2c_N r²/d² ve liminf T/r² ≥ 2/(πd²); uç bantlarda T/r² → ∞. Tek hakem (Neon, en yüksek efor) okudu, ölümcül bulgu yok, altı yama. Hélein teoremine atıfla dayanıyor. İkinci hakem Codex de ölümcül bulgu bulmadı (2026-11-28). 2/(πd²) bir asimptotik alt sınırdır, ulaşılır olduğu kanıtlı değil.
2. Uç bantlarda doğrusal yasa T ≥ c·Δ/W (N ≥ 3). Kısmi sonuç ([proof_extremal.md](proof_extremal.md), 2026-11-28, Opus yazdı; Neon hakem okudu: Lemma G ve Teorem E kabul, iki onarılabilir boşluk ve dört küçük nokta yamandı): 2'den m'ye kadar bantlar birbirine Δ/8 içinde kalıyor ve (m+1). bant en az ηW yukarıdaysa T ≥ c(N, d, η)·r (Teorem E; m = 2'de r → 0 sabiti 1/(2πd²(1 + η⁻²))). Karşı örnek varsa üçüncü bant kabarcığın 3λ_π yakınında ikinciye o(W) kadar yaklaşmak zorunda (Sonuç E2). Genel durum tek bir kestirime indirgendi, o kestirim kanıtlanmadı (Teorem F). Yerel bir argümanla kanıtlanamayacağı açık bir kalem örneğiyle gösterildi; küresel bir neden sanı düzeyinde.
3. Sabitler: c₀, c(N, d, K) hesaplanmadı. Sanı: liminf T/r² ≥ 2/(πd²). Aile 16,3 veriyor, bunun çok üstünde.
4. Kapandı: Bölüm 3'ün kanıtı proof_three_band.md Teorem 3. Sonuç 5 orada: üç orbital, aynı konum, en yakın komşu için en küçük T, c′ r²/log(1/r) ile C₁ r² arasında; aralık ölçeğinde kabarcıklı bantlarda logaritmasız iki yönlü.

## 6. Önceki çalışmalar

Özet düzeyinde tarama (14 arama): orta bant için iz koşulu ihlalinin aralıkla ölçeklenmesi ve uç/orta ayrımı bulunmadı. En yakınlar: 2107.09039 (Kähler bant düzlüğü bant sayısıyla iyileşir, nicel aralık yasası yok), 2607.20624 (sonlu erimde ideal bant olmaz), 2107.06902 (sabit eğrilik iki bantta olmaz, üç ve üstünde olur), 2004.03609 (üç katlı düğümde metrik). Üç katlı düğümlü kiral yapı bilinen bir yapıdır; yeni olan ölçekleme ve ayrım.

Tam metin taraması (2026-11-27, bir Sonnet, dokuz makale ve on ek arama; okuma bir özetleyici model üzerinden, birebir değil, uzun sayfaların sonları eksik olabilir): (Δ/W)² ölçeklemesi ve orta/uç bant ayrımı hiçbirinde bulunmadı; iki bantta T'nin Δ/W ile orantılı bir alt sınırı da bulunmadı. En yakınlar: 2607.08702 (N = 3 alt örgü modelinde orta bant genelleştirilmiş birinci Landau düzeyi; iz ihlali ölçeklemesi yok), 2004.03609 ve 2102.04470 (çok katlı düğümlerde orta bandın metriği, sürekli model), 2610.36738 (yedi orbitalli modelde merkez bandın iz fazlalığı sayısal, ölçekleme yok), 1703.08006 ve 2107.06902 (iki bantta Berry eğriliği dalgalanmasının sabit alt sınırı, aralığa bağlı değil).
