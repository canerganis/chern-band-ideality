# Lean fizibilite turu 2: makalenin geri kalanı (2026-12-01)

Soru: `kappa_gt` (31/48 eşitsizliği) bitti. Makalede Lean'e taşınabilecek başka ne var, hangisi bir uzmanın güvenmek zorunda olduğu şeyi gerçekten azaltır?

Yöntem: `paper/main.tex` ve `app_*.tex` içindeki teoremler, kanıtların kullandığı yapı taşları ve yerel Mathlib (`lean/.lake`, tag v4.36.0) karşılaştırıldı. Lean prototipi yazılmadı. Tek ölçüm: A adayının sembolik ifadelerinin boyutu (sympy, scratchpad'de, aşağıda).

Kalibrasyon: ilk turun tahmini, 529 satırlık Lean tabanının (`efd287e`) üstüne "1200 ile 1600 satır daha" idi. Gerçekte eklenen yaklaşık 1010 satır oldu (149 satırlık isteğe bağlı `Equality.lean` dahil), yani tahmin biraz fazlaydı. O tahmin bir kernel denemesinden sonra yapılmıştı; bu turdaki satır sayıları denemesiz, kaba tahmin.

## Ayırıcı soru

Bir ifade Chern sayısını, bir haritanın derecesini ya da projektör alanının `T` fonksiyonelini nesne olarak kullanıyor mu? Mathlib'de S²'ye giden haritalar için derece, Chern sayısı, Sobolev haritaları, zayıf harmonik haritalar ve kabarcıklanma (bubbling) yok. Bunları kullanan her şey ya fizibil değil ya da yalnız "koşullu" yapılabilir (ana adımlar hipotez olarak alınır); o zaman güven kazancı az olur.

Mathlib'de olduğu kontrol edilenler: Chebyshev polinomları ve türev ekstremalliği (`eval_iterate_derivative_le_of_forall_abs_le_one`, `Chebyshev/Extremal.lean:283`: derecesi en çok n ve [−1,1]'de |P| ≤ 1 ise her x ≥ 1 için P⁽ᵏ⁾(x) ≤ Tₙ⁽ᵏ⁾(x)), Hermitian matris özdeğerleri ve Rayleigh bölümü, `arctan` türevi, türev ile improper integral (`integral_of_hasDerivAt_of_tendsto`), çember integrali ve Cauchy formülü, Weierstrass ℘. Dosya adı aramasında bulunmayanlar: Cauchy interlacing, Courant Fischer, Ky Fan, Weyl özdeğer eşitsizliği, Fejér çekirdeği, adıyla Bernstein eşitsizliği. Reel doğru üzerinde kullanılabilir bir rezidü teoremi olup olmadığına bakılmadı; ters türev yolu onu gerektirmiyor.

## Makaledeki her ifadenin durumu

| İfade | Lean | Neden |
|---|---|---|
| Prop J, kapalı form (appK:closed) | fizibil, aday A | sonlu boyutlu açık integral |
| Lemma sym, Lemma cubic, A = 0 değeri π/2 | fizibil, aday E | yalnız indirgenmiş integral hakkında |
| Prop appK:prop5 (31/48 eşitsizliği) | bitti | `kappa_gt`, `kappat_min` |
| Thm three(a) boşluk kısmı | fizibil, aday B | 3×3 matris cebiri; Chern kısmı değil |
| Thm U, Thm Uprime, Prop appK:R, A = 0 Adım 1 ve 2 | değil | derece ve kabarcıklanma |
| Thm family, Thm rangeD | değil (yalnız parçalar) | derece ve integral limiti; Chebyshev çarpanı gerçekleri aday C'ye girer |
| Thm larged | değil | Weierstrass zeta, Fejér, C^{2,1/2} yaklaşımı |
| Thm R, S, D, Q, V, Prop logbound ve sonuçları | değil | harmonik harita analizi, Hélein |
| Thm E, F, F′, doğrusal yasa | değil (ifade olarak) | Thm R ve Q'ya dayanıyor; içindeki sonlu boyutlu Lemma Q1 ve sabit zinciri aday D |
| Thm three(b), (c), Cor three | değil | `T`'nin asimptotiği, Thm R |
| Sayısal satırlar (çok cisim, eğimler 5/3, 5/6, a* LP değerleri) | kapsam dışı | kanıt değil, hesap |

## Fizibil adaylar

| # | Aday | Ne kanıtlanır | Okurun güvenmesi gereken | Eksik parça | Kaba tahmin | Güven kazancı |
|---|---|---|---|---|---|---|
| A | Kapalı form = torus integrali, Prop J dahil | `J(A,b)/π = j0 + j1 b + j2 b²`, her A > 0, A ≠ 1/2; A = 1/2'de 23/40, −22/15, 32/15 | `J`'nin Lean tanımı | `(1/2π)∫(α − β cos y)^(−m)` (m ≤ 4), yarım açı dönüşümü, Fubini | 2500 ile 5000 satır | yüksek |
| E | Range bir indirgenmiş problemin değeri | `Q` (range bir, `Dq(0) = z`) üzerinde `max(2,4A)·inf J(q,p)/π ≥ 31/48` her normalize range bir profil p için, eşitlik yalnız p = p_{1/2}, q = q_{11/32} + c p | A'nınki | A + simetri ortalaması + Lemma L2'nin log ıraksaması | A'nın üstüne 1000 ile 2000 | yüksek |
| B | Üç bant ailesi, boşluk | orta bant boşluğu tam ρ, yalnız k = 0'da; genişlik sınırı | matris tanımı | interlacing yok; Lemma 3sign onu `s₂ ≥ 0` için kullanıyor, açık kübik işaret testiyle aşılabilir görünüyor ama denenmedi | 400 ile 900 | düşük orta |
| C | Bernstein adımı | `0 ≤ f ≤ 1`, `f(0) = 0`, `Hess f(0) = aI`, range d ise `a ≤ d²/2`; `s_d` çarpanının gerçekleri | f'nin tanımı | çift trigonometrik polinomu `g(cos t)` yazmak; gerisi Mathlib teoremi (P = 1 − 2g, k = 1, x = 1 verir −2g′(1) ≤ d²) | 200 ile 400 | düşük |
| D | Sabit paketi | Lemma Q1, Thm F′ sabit zinciri (5216, 2728, 43648), V(b)'deki 4π/3, en yakın komşu a* = 1/4 ve 1/3 | tanımlar | yok denecek kadar az | 300 ile 600 | düşük |

### A: neden öne çıkıyor

Makale üç adımı "computer assisted" diye işaretliyor: Prop J (`exact_J.py`), kapalı form (`exact_J_A.py`) ve 31/48 eşitsizliği (`cert_kappa1.py`). Üçüncüsü artık Lean'de, ama Lean teoremi `j0, j1, j2`'yi kapalı formlar olarak alıyor. Makale bunu kendisi söylüyor. Zayıf halka burası: appendix'e göre `exact_J_A.py` sympy'nin kısmi kesirlerine ve sembolik integraline güveniyor, kesirleri yeniden birleştirmiyor, ters türevleri türevleyip kontrol etmiyor ve sonucu sonlu sayıda istisnai parametre dışında veriyor.

Okurun güvenmesi gereken şey: `J` Lean'de doğrudan türevle tanımlanmalı, yani `∂z(q_b/p_A)` Mathlib türeviyle yazılıp integrali alınmalı. Appendix'teki `G/p_A⁴` formu elle türetilmiş; Lean onu tanım olarak alırsa o el adımı dışarıda kalır. Türevden `G/p_A⁴`'e geçiş bir cebir kimliği, Lean'de kanıtlanabilir ve kanıtlanmalı.

Ölçülen boyutlar (sympy, `measure.py`, scratchpad): A = 1/2'deki integrandın payı 35 terim, t ve s'de derece 8, b'de 2, katsayılar en çok iki basamak. Genel A için `G(X,Y)` 126 terim, X ve Y'de derece 4, A ve b'de 2. Bu boyutlar `ring` ve `field_simp` için küçük. Parametreli kısmi kesirler daha büyük olacak ama ölçülmedi. Asıl risk cebirde değil, integral bürokrasisinde: Fubini, torus ile R² arasında yarım açı dönüşümü, improper integraller.

A < 1/2 tarafı: makale analitik devamla kanıtlıyor. Mathlib'de identity theorem var, ama parametreli integralin holomorfluğu ek iş. Muhtemelen daha ucuzu A < 1/2 için aynı hesabı `artanh` dalıyla doğrudan yapmak; `L(t) = ∫₀¹ ds/(1+ts²)` tanımı iki dalı zaten birleştiriyor.

### E: A'nın doğal devamı

Lemma sym ve Lemma cubic, Thm K'nın indirgemesinde dereceye ihtiyaç duymayan iki adım. Sym, minimizörler kümesi yerine konvekslikle daha kısa yapılabilir: sonlu `J`'li her q için simetri ortalaması `q_b` ailesine düşer ve `J` ikinci dereceden ve negatif olmadığı için ortalama `J`'yi artırmaz. Cubic, Lemma L2'nin log ıraksaması (`64|c3|²` terimi) ile kanıtlanıyor; bu kısım daha pahalı. A = 0 durumunun son değeri `J(q_{1/2}, p⁽⁰⁾) = π/2` de açık bir integral, kolay. A ve E birlikte bittiğinde Lean'deki ifade şu olur:

> Her normalize range bir profil (p, q) için `max(2,4A)·J(q,p)/π ≥ 31/48`, eşitlik yalnız p = p_{1/2}, q = q_{11/32} + c p'de (A = 0 profilinde değer 1).

O zaman bir uzmanın elle okuması gereken kısım yalnız Prop appK:R (sonsuz dizi ve kabarcıklanmadan indirgenmiş sınıra geçiş) ve A = 0 durumunun Adım 1 ile 2'si kalır. Makaledeki üç "computer assisted" adımın üçü de Lean'de olur.

## Öneri

Uzmanın güven yükünü değiştiren tek yol A, ardından E. Önerdiğim sıra:

1. Pilot: Prop J tek başına, `J(1/2, b)/π = 23/40 − (22/15) b + (32/15) b²`, `J` türevle tanımlı. Parametre yok, en düşük risk. Kaba tahmin 1000 ile 1800 satır. Açık söylemek gerekirse pilot zayıf halkayı (`exact_J_A.py`) henüz kapatmaz; yalnız A = 1/2'deki Lean değerini torus integraline bağlar ve integral bürokrasisinin ne kadar tuttuğunu ölçer. Thm family'nin üst sınırı da bu sayıya dayandığı için kendi başına da değeri var.
2. Pilot tutarsa A > 1/2, sonra A < 1/2, sonra `kappa_gt` ile birleştirme. "Computer assisted" listesi ancak bu adımdan sonra sıfıra iner.
3. Ardından E (sym, A = 0 değeri, en son cubic).

B, C, D zararsız ama güven kazancı düşük: elementer adımlar, AI hakemlerce okunmuş, bir uzmanın zaten kafadan kontrol edeceği türden. Asıl darboğaz hâlâ insan okur; bu tur onu değiştirmiyor, ama A ve E bir uzmana yazılacak e-postada "tek elle okunacak yer şu lemma" diyebilmeyi sağlar.

Bütçe ve kural: kota kaldırma kararı yalnız 31/48 işi içindi (`lean-quota` hafızası); A için ayrı onay gerekir. `lean/` altında tek yazar kuralı geçerli. Bu rapor için `lean/`, `paper/` ve `release/` yalnız okundu, değiştirilmedi.
