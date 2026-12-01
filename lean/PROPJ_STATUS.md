# Proposition J in Lean: durum (2026-12-01)

## Sonuç

Kanıtlandı, sorry yok, yeni axiom yok, `native_decide` yok, `decide` yok:

| Teorem | İfade |
|---|---|
| `Qgeo.PropJ.propJ` | her gerçek `b` için `J b / π = 23/40 − 22/15·b + 32/15·b²` |
| `Qgeo.PropJ.propJ_min` | `J (11/32) = 31π/96` |
| `Qgeo.PropJ.propJ_le` | her `b` için `J (11/32) ≤ J b` |
| `Qgeo.PropJ.J_integrable` | integrand kare üzerinde Lebesgue integrallenebilir, yani `J` gerçek bir integral (Lean'in integrallenemeyen fonksiyona verdiği 0 değil) |

`exact_J.py` ile aynı: üç katsayı 23/40, −22/15, 32/15, `b* = 11/32`, `J(b*)/π = 31/96` (`2J/π = 31/48`). Not: `qgeo/out_exact_J.txt` yalnız payda satırını içeriyor, değerleri içermiyor; karşılaştırma `main.tex` (Prop. J ve Appendix `app:family`) ve `exact_J.py`'nin bu oturumda yeniden çalıştırılmasıyla yapıldı (`python -I exact_J.py`, çıktı değiştirilmeden):

```
J0/pi = 23/40
J1/pi = -22/15
J2/pi = 32/15
b* = 11/32   J(b*)/pi = 31/96   kappa = 2 J/pi = 31/48
```

`#print axioms` (`lake build` çıktısı):

```
'Qgeo.PropJ.propJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.PropJ.propJ_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.PropJ.propJ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.PropJ.J_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Okurun güvenmesi gereken tek dosya: `Qgeo/PropJDefs.lean`

Tam metin, dosyanın aynısı (47 satır):

```lean
import Mathlib

/-!
# Definitions behind Proposition J

Copied from `qgeo/paper/main.tex` (Section 2 and the lines before Proposition `prop:J`):

* `k = (k_x, k_y)` runs over the torus, integrals over it are over the square `[-π, π]²` with
  Lebesgue measure;
* `p = 3/2 - (cos k_x + cos k_y)/2 - cos k_x cos k_y / 2`;
* `q_b = (1-b)(sin k_x + i sin k_y) + b(sin k_x cos k_y + i sin k_y cos k_x)`;
* `∂_z = (∂_x - i ∂_y)/2`;
* `J(b) = ∫ |∂_z(q_b/p)|² d²k`.

The partial derivatives are Mathlib's `deriv` of the one variable slices. At `k = 0`, where
`p = 0`, `deriv` returns a junk value; this is one point and does not change the integral.
Nothing else (no hand derived form of the integrand) is assumed: the reduction of the integrand
to a rational function of `cos k_x`, `cos k_y` is proved in `PropJ.lean`.
-/

noncomputable section

namespace Qgeo.PropJ

open Complex

/-- `p(k) = 3/2 - (cos k_x + cos k_y)/2 - cos k_x cos k_y / 2`. -/
def p (x y : ℝ) : ℝ :=
  3 / 2 - (Real.cos x + Real.cos y) / 2 - Real.cos x * Real.cos y / 2

/-- `q_b(k) = (1-b)(sin k_x + i sin k_y) + b(sin k_x cos k_y + i sin k_y cos k_x)`. -/
def q (b x y : ℝ) : ℂ :=
  (1 - b) * (Real.sin x + I * Real.sin y)
    + b * (Real.sin x * Real.cos y + I * Real.sin y * Real.cos x)

/-- `∂_z f = (∂_x f - i ∂_y f)/2`. -/
def dz (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (deriv (fun s => f s y) x - I * deriv (fun s => f x s) y) / 2

/-- The fundamental square `[-π, π]²` of the torus. -/
def square : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi

/-- `J(b) = ∫_{[-π,π]²} |∂_z(q_b/p)|² d²k`. -/
def J (b : ℝ) : ℝ :=
  ∫ k in square, ‖dz (fun x y => q b x y / (p x y : ℂ)) k.1 k.2‖ ^ 2

end Qgeo.PropJ
```

Kısmi türevler Mathlib `deriv`'i. Appendix'teki elle türetilmiş `G/p⁴` formu tanım olarak alınmadı; `deriv` integrandının `p ≠ 0` olan her noktada rasyonel forma eşit olduğu kanıtlandı (`dens_eq`). `k = 0`'da `deriv` anlamsız bir değer döner; bu tek nokta, `k_x = 0` doğrusu sıfır ölçülü olduğu için integrali etkilemez (`dens_ae`). Tanımın şekli diğer oturumun `Qgeo/Torus.lean`'indeki `Jint` ile aynı (dilim `deriv`, `Icc` karesi üzerinde küme integrali); `Jint (1/2) b = J b` köprüsü bir `ring` meselesi olmalı, yapılmadı.

## Derleme

```powershell
$env:PATH = "<home>\.elan\bin;" + $env:PATH
cd "<home>\Projects\New materials formula\lean"
lake build
```

`Qgeo.lean` yeni dosyayı import ediyor. `PropJAlg` yaklaşık 30 s, `PropJ` yaklaşık 30 s (sıcak Mathlib önbelleğiyle); tüm `lake build` yaklaşık 1 dakika.

## Kanıtın yolu

Rezidü yok, `tan` yarım açı dönüşümü yok, improper integral yok.

1. **İntegrand** (`dens_eq`): `p ≠ 0` iken `|∂z(q_b/p)|² = RP b (cos k_x) (cos k_y)`, `RP = (NrP² + (1−X²)(1−Y²)MP²)/p⁴`. Türevler `HasDerivAt` ile, `sin² + cos² = 1` `linear_combination` ile.
2. **Fubini** (`integrableOn_RPf`, `J_formula`): `integrable_prod_iff` ve `setIntegral_prod`. Sınırlılık kanıtlanmadı, gerekmedi: `k_x ≠ 0` dilimleri sürekli, iç integral kapalı formda, kapalı form `[-π, π]`'de sürekli. Bu, `k = 0` civarındaki `N = O(|z|⁴)` tahminini atlıyor.
3. **İç integral** (`inner_integral`): `σ = |sin(k_x/2)|`, `cos k_x = 1 − 2σ²`, `p = (1+σ²) − (1−σ²) cos y`. Açık ters türev `c4·y + sin y·T(cos y)/p³ + (K/2σ)·Θ(y)`, `Θ(y) = y + 2 arctan(r sin y/(1 − r cos y))`, `r = (1−σ)/(1+σ)`, `Θ' = 2σ/p` (Poisson çekirdeği). Θ tüm doğruda türevlenebilir, uçlarda arctan terimi sıfır; `[-π, π]` üzerinde tek FTC. Sonuç `π fP(σ)`, `fP = P(σ)/(32(1+σ)³)`, `σ ∈ [0,1]`'de tekilliksiz.
4. **Dış integral** (`outer_integral`): çiftlikle `2∫₀^π`, ters türev `2 cos(x/2) QP(sin(x/2))/(1+sin(x/2))³`, π terimi yok. `J/π = −4 QP(0)`.

Kapalı formlar (`T`, `c4`, `K`, `fP`, `QP`) sympy ile bulundu, Lean yalnız onları doğruluyor; sympy betikleri kanıtın parçası değil.

## Satır sayısı ve bürokrasinin maliyeti

| Parça | Dosya | Satır |
|---|---|---|
| Tanımlar | `PropJDefs.lean` | 47 (kod 20) |
| Cebir kimlikleri (üretilmiş polinomlar dahil) | `PropJAlg.lean` | 175 |
| Adım 1, `deriv` → rasyonel form | `PropJ.lean` | 83 |
| Adım 3, iç integral (Θ, FTC) | `PropJ.lean` | 104 |
| Adım 4, dış integral (FTC, çiftlik) | `PropJ.lean` | 92 |
| Adım 2, Fubini, sıfır ölçülü kümeler, ölçülebilirlik, birleştirme | `PropJ.lean` | 123 |
| Ana teoremler, `#print axioms` | `PropJ.lean` | 30 |
| Başlık yorumu, importlar | `PropJ.lean` | 23 |
| Toplam | | 677 |

Fizibilite raporunun pilot tahmini 1000 ile 1800 satırdı; gerçek 677. Korkulan bürokrasi küçük çıktı: Fubini ve ölçü kuramı yaklaşık 120 satır, değişken dönüşümü ve improper integral sıfır satır (ikisi de pürüzsüz açık ters türevlerle atlandı). En ağır `ring` (iç kimlik, `σ`'da derece 18 civarı, `b`'de 2) birkaç saniye. Zaman çoğunlukla Lean'in birleştirme tuzaklarında geçti (bir `whnf` zaman aşımı, `Pi` uygulama biçimleri), matematikte değil.

## Genel A > 1/2 kapalı formu için güncellenmiş tahmin (`exact_J_A.py`, Lemma `appK:closed`)

Yeniden kullanılabilenler: Adım 1 ve 2 neredeyse aynen (`p_A > 0` için `A > 0` koşulu eklenir), Θ fikri (diğer oturumun `TrigInt.lean`'i aynı yolu `α, β, S` ile genel kuruyor), FTC iskeleti.

Yeni olanlar:
* `S = √(α² − β²) = 2σ√(1 + (2A−1)σ²)` artık polinom değil. İç sonuç `r₁(σ) + r₂(σ)/√(1 + h²σ²)`, `h² = 2A−1`. `Real.sqrt` türevi ve pozitiflik gerekiyor.
* Dış ters türev arctan (A > 1/2) ya da log/artanh (A < 1/2) içerecek; değeri `arctan h / h = L(2A−1)`'e bağlamak için mevcut `Enclosure.lean` köprüleri (`h L(h²) = arctan h`, `2g L(−g²) = log((1+g)/(1−g))`) kullanılabilir. Bu ters türevin biçimi henüz bulunmadı; ana risk burası.
* Cebir parametrik olur (`A`, `σ`, `b`; `G` 126 terim). `ring` süresi birkaç saniyeden dakikalara çıkabilir; gerekirse `b` kuvvetlerine bölünür.
* Kısmi kesir yok, dolayısıyla `exact_J_A.py`'deki "sonlu istisnai A kümesi" sorunu da yok. A < 1/2'de iç katsayılardaki `β` kutbu tek bir `k_x`'te, sıfır ölçülü; analitik devam gerekmeden doğrudan hesap mümkün görünüyor.

Tahmin: A > 1/2 için 900 ile 1500 satır, A < 1/2 dalı için 500 ile 900 satır daha, `kappa_gt` ile birleştirme 100 ile 200 satır. Toplam 1500 ile 2600; önceki 2500 ile 5000 tahmininin alt yarısı. Pilot tahminin yaklaşık 0.4 ile 0.7 katında kaldı; bu oranı genel duruma aynen taşımıyorum, çünkü kök içeren dış ters türev bu pilotta hiç sınanmadı.

## Köprü ve genel A (güncelleme, 2026-12-01)

Diğer oturum (`qgeo-lean`) genel A'yı bitirdi: `Qgeo.J_closed` (Lemma `appK:closed`, her `A > 0`, `A ≠ 1/2`), `Qgeo.J_half` (Prop. J, holomorfi ve özdeşlik teoremiyle), `Qgeo.kappaInt_gt`, `Qgeo.kappaInt_min`. Ayrıntı `STATUS.md`.

`Qgeo/PropJBridge.lean` iki tanımı bağlıyor:

| Teorem | İfade |
|---|---|
| `Qgeo.Jint_half_eq_J` | her `b` için `Jint (1/2) b = PropJ.J b` |
| `Qgeo.J_half_via_propJ` | `Jint (1/2) b / π = 23/40 − 22/15 b + 32/15 b²`, `PropJ.propJ` üzerinden |

```
'Qgeo.Jint_half_eq_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.J_half_via_propJ' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Böylece Prop. J'nin Lean'de birbirinden bağımsız iki kanıtı var: doğrudan (`PropJ.propJ`, açık ters türevler) ve analitik devamla (`Qgeo.J_half`). İkisi aynı tanım üzerinde aynı sonucu veriyor.

Not: `qgeo-lean`'in `0c1c90c` commit'i `Qgeo.lean`'deki `import Qgeo.PropJ` satırını silmişti; `import Qgeo.PropJBridge` ile geri geldi (köprü `PropJ`'yi de import ediyor). Tam `lake build` temiz, yaklaşık 6 dakika.

## Açık kalanlar

* Formalize edilmeyen: bant probleminden indirgeme. Lemma `appK:sym` sonradan kanıtlandı, bkz. `SYM_STATUS.md`.
* `exact_J.py`'nin kodu denetlenmedi; yalnız çıktısı karşılaştırıldı.
