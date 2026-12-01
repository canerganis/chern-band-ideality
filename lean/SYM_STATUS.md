# Lemma appK:sym, appK:cubic ve A = 0 değeri in Lean: durum (2026-12-01)

## Sonuç

Üçü de kanıtlandı. Sorry yok, yeni axiom yok, `native_decide` yok. `decide` yalnız iki küçük `Finset` üyelik testinde (kernel ile).

| Teorem | İfade |
|---|---|
| `Qgeo.Sym.sym` | **Lemma appK:sym.** `A > 0` için `min_{q̃ ∈ 𝒬} J(q̃, p_A) = min_b J(A, b)`. İki küme aynı en küçük elemana sahip, iki minimum da alınıyor, değer sonlu. |
| `Qgeo.Sym.exists_qb_le` | Çekirdek, **her gerçek A için** (A = 0 dahil): her `q̃ ∈ 𝒬` için bir `b` var, `J(q_b, p_A) ≤ J(q̃, p_A)`. `∇q̃(π, π) = 0` ise `b = 1/2`. |
| `Qgeo.Sym.cubic` | **Lemma appK:cubic.** `(s₁, s₂) ≠ 0` ise her `q̃ ∈ 𝒬` için `J(q̃, p) = ∞` (`p` kübik terimli normal form, her gerçek A). |
| `Qgeo.Sym.J_A0` | **A = 0 değeri:** `J(q_{1/2}, p⁽⁰⁾) = π/2`. |
| `Qgeo.Sym.qb_mem_Q` | Her `q_b` 𝒬 içinde. |
| `Qgeo.Sym.pbar_pA` | `p̄ = max p_A = max(2, 4A)`. |
| `Qgeo.Sym.bound_pos` | `A > 0`, her `q̃ ∈ 𝒬`: `(p̄/π)·J(q̃, p_A) ≥ 31/48`. |
| `Qgeo.Sym.bound_A0` | `A = 0`, `∇q̃(π, π) = 0` olan her `q̃ ∈ 𝒬`: `(p̄/π)·J(q̃, p⁽⁰⁾) ≥ 1`. |
| `Qgeo.Sym.reduced_bound` | İkisinin birleşimi, `p = p_A`, `A ≥ 0`. |
| `Qgeo.Sym.reduced_bound_normal` | **Birleşik ifade:** her normal form `p ≥ 0` (kübik terimli) ve her `q̃ ∈ 𝒬` için `(p̄/π)·J(q̃, p) ≥ 31/48`; yalnız `A = 0`, `s = 0` durumunda `∇q̃(π, π) = 0` hipoteziyle. |

`J` değerleri `[0, ∞]` içinde (alt Lebesgue integrali), makaledeki gibi. Bochner integrali kullanılsaydı integrallenemeyen `q̃` için Lean 0 verirdi ve lemma Lean'de yanlış olurdu.

## Bulgu: görevdeki birleşik ifade A = 0'da yanlış (makalede boşluk değil)

"Her normalize range bir profil (p, q) için `max(2,4A)·J(q,p)/π ≥ 31/48`" ifadesi A = 0'da tüm 𝒬 üzerinde tutmuyor. Sayısal hesap (orta nokta kuralı, 2000², appendix'teki `G/p⁴` formülü):

```
J(q_b, p⁽⁰⁾)/π = 1/3 − 2b/3 + 2b²   (b = 0, 1/4, 1/2, 3/4, 1 noktalarında 1e-6 içinde)
b = 1/6:  (2/π)·J = 5/9 = 0.5556 < 31/48 = 0.6458
```

Her `q_b` 𝒬 içinde. Makale bunu kendisi söylüyor (Bölüm `appK:sec:A0`: "(appK:31) alone is not enough") ve A = 0'ı Lemma `appK:A0`'ın Adım 1 ve 2'si ile kapatıyor. Bu adımlar haritalar dizisini kullanıyor (kabarcıklanma), Lean'de değil. Bu yüzden Lean ifadesi A = 0'da Adım 2'nin sonucunu (`∇q̃(π, π) = 0`) hipotez olarak alıyor. `5/9` ve `1/3 − 2b/3 + 2b²` yalnız sayısal, Lean'de değil.

## Kanıtın yolu

Makalenin yolu: Lemma `appK:L2` ile `𝒬_fin` afin alt uzayı, minimizör kümesi, simetri. Lean'deki yol daha kısa: dışbükeylik.

1. Üç simetri `σ₁ q(k) = −q(−k)`, `σ₂ q(k) = −i q(𝓡k)`, `σ₃ q(k) = conj q(k_x, −k_y)` için `J(σq, p_A) = J(q, p_A)`. `∂_z(σ₂f) = (∂_z f)∘𝓡` ve `∂_z(σ₃f)(k) = conj (∂_z f)(k_x, −k_y)`, türevlenebilirlik varsaymadan (`deriv_comp_neg`, `deriv.star`). Kare `[−π, π]²` kendine gidiyor, periyodiklik gerekmiyor.
2. Noktasal `|(a+b)/2|² ≤ (|a|²+|b|²)/2`, buradan `J((q + σq)/2) ≤ J(q)`. Sonluluk gerekmiyor.
3. Sırayla `σ₁`, `σ₂`, `σ₃` ortalaması `q_b`'ye düşüyor, `b = Re((d₆ − i d₇)/2)` (`d₆`, `d₇`: `sin k_x cos k_y` ve `cos k_x sin k_y` katsayıları). Bunun için yalnız `∂_z q̃(0) = 1` gerekiyor.
4. `A > 0`: `J(q_b, p_A)` mevcut `Qgeo.Jint` ile aynı (sıfır ölçülü küme farkı). Bağlantı `Jint_eq_jt` ve `kappaInt_min` üzerinden.
5. A = 0 değeri: `p⁽⁰⁾ ≠ 0` olan yerde `|∂_z(q_{1/2}/p⁽⁰⁾)|² = (cos k_x − cos k_y)²/(16(1 − cos k_x cos k_y)²)` (`Qgeo.Jdens_eq` ve `16G = (X−Y)²(1−XY)²`). Tonelli. İç integral `Qgeo.intInv` ile `2π/(16(1+|sin k_x|))`. Dış integral `−cos x/(1+sin x)` ters türeviyle `4`. Kutupsal koordinat ve improper integral yok.

6. Lemma cubic (`Cubic.lean`, `CubicAlg.lean`). `2p²·∂_z(q̃/p) = N₃(sin k_x, sin k_y) + Rem`: `N₃` homojen kübik, `Rem`'in her terimi `X²`, `XY`, `Y²`, `XUV`, `YUV`'den birine bölünüyor (`X = 1 − cos k_x`, `U = sin k_x`). Özdeşliği Lean `linear_combination` ile kontrol ediyor; tek girdi `sin² + cos² = 1` ve `i² = −1`. Taylor sınırı yok: `X − U²/2 = X²/2` tam özdeşlik. `|Rem| ≤ B|k|⁴` (sürekli katsayıların kompakt kümede sınırlı olması). `N₃`'ün `u³` ve `v³` katsayıları için `a₀ + i a₃ = (s₁ + i s₂)/2`, `q̃`'dan bağımsız; yani `s ≠ 0` ise kübik iki eksenden birinde sıfır değil. O eksen çevresindeki ince sektörde `|N| ≥ c k_x³`, `0 < p ≤ C k_x²`, dolayısıyla `|∂_z(q̃/p)|² ≥ c'/k_x²` ve sektör üzerindeki integral `∫₀^δ 2mc'/k_x dk_x = ∞`. Katsayılar ve kofaktörler `sim/gen_cubic.py` (sympy) ile bulundu; betik kanıtın parçası değil, yeniden üretmek için.

Makaleden sapmalar: Lemma `appK:L2` ve minimizörün varlığı kullanılmadı, gerekmiyor. A = 0'da Adım 3'ün 4. maddesi (L2) yerine aynı simetri ortalaması kullanıldı; sonuç eşitlik değil `≥`, Adım 5 için yeterli. Lemma cubic'te L2'nin log asimptotiği yerine daha kaba bir alt sınır (sektör) kullanıldı; ıraksama için yeterli, `64|c₃|²` katsayısını vermiyor.

Makale ile karşılaştırma (`sim/check_cubic_L2.py`, sympy, çıktı aşağıda): Lean'deki kübik `N₃`, makalenin Lemma `appK:L2` formülüyle birebir aynı: `N₃ = (|z|⁴/2)·∂_z g`, `∂_z g = −8c₃ z/z̄² + (2α − 4c₁)/z̄ − (2γ − 4c̄₃) z̄/z²`, `c₃`, `c₁` eq. `appK:c3`'ten, `α`, `γ` `q̃`'nın ikinci dereceden Taylor kısmından. Ayrıca `N₃`, gerçek payın `(t k_x, t k_y)` boyunca Taylor açılımının `t³` katsayısına eşit; `t⁰, t¹, t²` katsayıları sıfır.

```
Lean N3 - paper (|z|^4/2) dz g = 0
order t^0..t^2: [0, 0, 0]
Lean N3 - Taylor cubic = 0
```

Kapsam: Lean'de kanıtlanan üç ifade makaledeki ifadelerin kendisi (tanımlar birebir). Kanıtlar makalenin yolunu izlemiyor, bu yüzden şunlar Lean'de **denetlenmedi**: Lemma `appK:L2`'nin kendisi (açılımın kalan terim tahminleri ve `64|c₃|²` log katsayısı), `𝒬_fin`'in afin alt uzay olduğu, minimizör kümesi argümanı. L2'nin `∂_z g` formülü yalnız yukarıdaki sympy karşılaştırmasıyla (range bir `q̃` ve normal form `p` için) doğrulandı. Bu kapsamda boşluk bulunmadı.

## Kanıtlanmayan

* Lemma `appK:A0`'ın Adım 1 ve 2'si, Prop `appK:R`, bant probleminden indirgeme: fizibil değil, iddia edilmiyor.
* Normal formun türetilmesi (dokuz katsayı, altı koşul): yok, `pN` doğrudan tanımlandı.

## Okurun güvenmesi gereken dosya: `Qgeo/SymDefs.lean`

Tam metin (82 satır, kod 50). `pA`, `qb`, `dz`, `square` gövdeleri `Qgeo/Torus.lean` ile aynı, `rfl` ile örtüşüyor. Ana ifadeler yalnız bu dosyadaki tanımları kullanıyor; `Qgeo.Jint` ve `Qgeo.kappaInt` yalnız kanıtların içinde.

```lean
import Mathlib

/-!
# Definitions behind Lemma `appK:sym`, Lemma `appK:cubic` and the `A = 0` value

Copied from `qgeo/paper/main.tex` (Section 2, "Models") and `qgeo/paper/app_kappa1.tex`
(Sections `appK:sec:conv`, `appK:sec:normal`, `appK:sec:qb`, `appK:sec:A0`):

* `k = (k_x, k_y) ∈ 𝕋² = ℝ²/2πℤ²`, integrals over `𝕋²` are over the square `[-π, π]²` with
  Lebesgue measure.
* `∂_z = (∂_x - i ∂_y)/2`, `∂_z̄ = (∂_x + i ∂_y)/2`. The partial derivatives are Mathlib's
  `deriv` of the one variable slices.
* Range `d` means `Σ_{|R_x|,|R_y| ≤ d} c_R e^{i k·R}`; a complex trigonometric polynomial of
  range one has complex `c_R` with `|R_x|, |R_y| ≤ 1`.
* `𝒬 = {q̃ of range one : q̃(0) = 0, ∂_z q̃(0) = 1, ∂_z̄ q̃(0) = 0}`.
* `J(q, f) = ∫_{f > 0} |∂_z(q/f)|² d²k ∈ [0, ∞]`. This is a lower Lebesgue integral (`∫⁻`), so
  the value `∞` is allowed, as in the paper.
* The normal form `p = (A+1) - A(cos k_x + cos k_y) - (1-A) cos k_x cos k_y
  + s₁ sin k_x (1 - cos k_y) + s₂ sin k_y (1 - cos k_x)`; `p_A` is the case `s₁ = s₂ = 0`.
* `q_b = (1-b)(sin k_x + i sin k_y) + b(sin k_x cos k_y + i sin k_y cos k_x)` and
  `J(A, b) = ∫_𝕋 |∂_z(q_b/p_A)|²`.
* `p̄ = max p`.

Nothing else is assumed. `pA`, `qb`, `dz` and `square` have the same bodies as in
`Qgeo/Torus.lean`, so they agree with the definitions there by `rfl`.
-/

noncomputable section

namespace Qgeo.Sym

open Complex MeasureTheory
open scoped ENNReal

/-- The fundamental square `[-π, π]²` of `𝕋²`. -/
def square : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi

/-- `∂_z f = (∂_x f - i ∂_y f)/2`. -/
def dz (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (deriv (fun s => f s y) x - Complex.I * deriv (fun s => f x s) y) / 2

/-- `∂_z̄ f = (∂_x f + i ∂_y f)/2`. -/
def dzb (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (deriv (fun s => f s y) x + Complex.I * deriv (fun s => f x s) y) / 2

/-- `q` is a complex trigonometric polynomial of range one:
`q(k) = Σ_{|m|,|n| ≤ 1} c_{mn} e^{i(m k_x + n k_y)}`. -/
def RangeOne (q : ℝ → ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ,
    q x y = ∑ m ∈ ({-1, 0, 1} : Finset ℤ), ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
      c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))

/-- The admissible transverse profiles `𝒬`. -/
def Q : Set (ℝ → ℝ → ℂ) :=
  {q | RangeOne q ∧ q 0 0 = 0 ∧ dz q 0 0 = 1 ∧ dzb q 0 0 = 0}

/-- `J(q, f) = ∫_{f > 0} |∂_z(q/f)|² d²k`, with values in `[0, ∞]`. -/
def J (q : ℝ → ℝ → ℂ) (f : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ k in square ∩ {k | 0 < f k.1 k.2},
    ENNReal.ofReal (‖dz (fun x y => q x y / (f x y : ℂ)) k.1 k.2‖ ^ 2)

/-- `p_A(k)`. -/
def pA (A x y : ℝ) : ℝ :=
  (A + 1) - A * (Real.cos x + Real.cos y) - (1 - A) * Real.cos x * Real.cos y

/-- The normal form of a range one profile, with the cubic terms `s₁`, `s₂`. -/
def pN (A s₁ s₂ x y : ℝ) : ℝ :=
  pA A x y + s₁ * Real.sin x * (1 - Real.cos y) + s₂ * Real.sin y * (1 - Real.cos x)

/-- `q_b(k)`. -/
def qb (b x y : ℝ) : ℂ :=
  (1 - b) * (Real.sin x + Complex.I * Real.sin y)
    + b * (Real.sin x * Real.cos y + Complex.I * Real.sin y * Real.cos x)

/-- `J(A, b) = ∫_𝕋 |∂_z(q_b/p_A)|²`, with values in `[0, ∞]`. -/
def JAb (A b : ℝ) : ℝ≥0∞ :=
  ∫⁻ k in square, ENNReal.ofReal (‖dz (fun x y => qb b x y / (pA A x y : ℂ)) k.1 k.2‖ ^ 2)

/-- `p̄ = max p` over `𝕋²`. -/
def pbar (p : ℝ → ℝ → ℝ) : ℝ := sSup ((fun k : ℝ × ℝ => p k.1 k.2) '' square)

end Qgeo.Sym
```

`RangeOne` makalenin range tanımını (`main.tex`, "Models": `Σ_{|R_x|,|R_y| ≤ d} c_R e^{ik·R}`) birebir izliyor. `rangeOne_iff`, bunun dokuz `{1, cos, sin}(k_x) × {1, cos, sin}(k_y)` çarpımıyla aynı uzay olduğunu kanıtlıyor.

Ana ifadeler (`SymPos.lean`, `SymA0.lean`, `Cubic.lean`, `SymMain.lean`):

```lean
theorem sym {A : ℝ} (hA : 0 < A) :
    ∃ m : ℝ≥0∞, m ≠ ⊤ ∧ IsLeast ((fun q => J q (pA A)) '' Q) m ∧ IsLeast (Set.range (JAb A)) m

theorem J_A0 : J (qb (1 / 2)) (pA 0) = ENNReal.ofReal (π / 2)

theorem cubic {A s₁ s₂ : ℝ} (hs : (s₁, s₂) ≠ (0, 0)) {q : ℝ → ℝ → ℂ} (hq : q ∈ Q) :
    J q (pN A s₁ s₂) = ⊤

theorem reduced_bound_normal {A s₁ s₂ : ℝ} (hp : ∀ x y, 0 ≤ pN A s₁ s₂ x y)
    {q : ℝ → ℝ → ℂ} (hq : q ∈ Q)
    (h0 : A = 0 → (s₁, s₂) = (0, 0) →
      deriv (fun s => q s π) π = 0 ∧ deriv (fun s => q π s) π = 0) :
    ENNReal.ofReal (31 / 48) ≤ ENNReal.ofReal (pbar (pN A s₁ s₂) / π) * J q (pN A s₁ s₂)
```

## `#print axioms` (`lake build` çıktısı)

```
'Qgeo.Sym.rangeOne_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.Sym.exists_qb_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.Sym.qb_mem_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.Sym.sym' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.Sym.bound_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.Sym.pbar_pA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.Sym.J_A0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.Sym.bound_A0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.Sym.cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.Sym.reduced_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.Sym.reduced_bound_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Satır sayısı

| Dosya | İçerik | Satır |
|---|---|---|
| `SymDefs.lean` | tanımlar | 82 |
| `SymBasic.lean` | `T9` tabanı, üstel form ↔ `T9`, türevler, `∂_z(q/p)`, `σ₂`, `σ₃` | 233 |
| `SymAvg.lean` | ölçü koruyan dönüşümler, `J` değişmezliği, ortalama eşitsizliği, `exists_qb_le` | 313 |
| `SymPos.lean` | `Jint` köprüsü, `qb_mem_Q`, `p̄`, `sym`, `bound_pos` | 169 |
| `SymA0.lean` | `J_A0`, `bound_A0` | 256 |
| `CubicAlg.lean` | `2p²∂_z(q̃/p) = N₃ + Rem` (üretilmiş katsayılar, `linear_combination`) | 80 |
| `Cubic.lean` | `Rem` sınırı, sektör alt sınırı, `∫ dx/x = ∞`, `cubic` | 556 |
| `SymMain.lean` | `reduced_bound`, `reduced_bound_normal`, `#print axioms` | 85 |
| Toplam Lean | | 1774 |
| `sim/gen_cubic.py` | sympy, `CubicAlg` katsayılarını yeniden üretir (kanıtın parçası değil) | 78 |
| `sim/check_cubic_L2.py` | sympy, `N₃`'ü Lemma L2 ve Taylor ile karşılaştırır (kanıtın parçası değil) | 37 |

Fizibilite raporunun tahmini (A'nın üstüne E için 1000 ile 2000 satır) içinde: 1774. Lemma sym'in kendisi (dışbükeylik yolu) yaklaşık 550 satır, cubic yaklaşık 640.

## Derleme

```powershell
$env:PATH = "<home>\.elan\bin;" + $env:PATH
cd "<home>\Projects\New materials formula\lean"
lake build
```

`Qgeo.lean`'e yalnız `import Qgeo.SymMain` eklendi. Tam `lake build` temiz, sıcak önbellekle yaklaşık 1 dakika (ilk `import Mathlib` yükü bu makinede 10 dakikayı buldu).

## Açık kalanlar

* `J(q_b, p⁽⁰⁾)/π = 1/3 − 2b/3 + 2b²` (A = 0 karşı örneği) yalnız sayısal. Lean'e taşınabilir (aynı `intInv` yolu, `m ≤ 4`), yapılmadı.
* Eskiyen metinler (bu tur değiştirilmedi, karar sende): `main.tex`'teki "Not formalised: ... Lemma appK:sym" cümlesi; `lean/STATUS.md` ve `lean/PROPJ_STATUS.md` (Lemma sym formalize edilmedi diyor); `qgeo/lean_fizibilite.md` aday E (A = 0 için yanlış birleşik ifade, yukarıdaki bulgu).
