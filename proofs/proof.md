# Kanıt denemesi: T*(r)/r limitinin sınırları

Durum (2026-11-27): Teorem 1 koşulsuz. Teorem 2 açıkça yazılmış bir yozlaşmama varsayımı altında. Teorem 2'nin zayıf sonucu liminf T/r ≥ 2/(πd²) artık varsayımsız kanıtlı: [proof_unconditional.md](proof_unconditional.md) (Teorem U). Aşağıda "(H) dışındaki diziler için alt sınır kanıtlı değil" diyen cümleler bu sonuçtan önce yazıldı; yalnız keskin indirgenmiş sınır (a/(πℓ²)) J(q, f) için hâlâ geçerliler. İkisi de bağımsız bir uzman tarafından okunmadı. Kanıtlanmayanlar Bölüm 5'te.

## 0. Kurulum ve iki özdeşlik

h: T² → R³ \ {0}, derecesi en çok d olan gerçek trigonometrik polinom (harmonikler |rx|, |ry| ≤ d). n = h/|h|, |deg n| = 1. T = (1/8π) ∫ |∇n|² − 1, r = min|h| / max|h|. T*(r), gap oranı tam r olan modeller üzerinden T'nin infimumu.

h = (m, h₃), m = h₁ + i h₂ yazalım. D = |h| + h₃ ve w = m/D (kuzey kutbundan stereografik koordinat). z = kx + i ky. Gerekirse ky → −ky yansımasıyla yönelimi şöyle sabitliyoruz:

(Ö1) T = ∫ e d²k, e = (2/π) |∂_z w|² / (1 + |w|²)² ≥ 0.

Bu, E − 4π·deg = ∫ 8|∂_z w|²/(1+|w|²)² Bogomolny özdeşliğidir. 1 + |w|² = 2|h|/D olduğundan m = ρq için

(Ö2) e = (ρ²/2π) |N|² / (|h|² D²), N = D ∂_z q − q ∂_z D.

e yoğunluğu k düzleminin konformal dönüşümleri altında değişmez (e d²k korunur).

## 1. Kesin integral

p = 3/2 − (cos kx + cos ky)/2 − (cos kx cos ky)/2, q_b = (1−b)(sin kx + i sin ky) + b(sin kx cos ky + i sin ky cos kx), J(b) = ∫_{T²} |∂_z (q_b/p)|² d²k.

**Önerme 1.** J(b)/π = 23/40 − (22/15) b + (32/15) b². Minimum b = 11/32'de, J = 31π/96.

Kanıt. t = tan(kx/2), s = tan(ky/2) ile integrand R² üzerinde rasyonel olur, paydası (1+s²)(1+t²)(s²t²+s²+t²)⁴. s integrali üst yarı düzlemdeki iki kutbun kalıntısıyla (s = i basit, s = i t/√(1+t²) dördüncü mertebe), t integrali c = t/√(1+t²) = 2u/(1+u²) dönüşümünden sonra rasyonel fonksiyon integrali olarak alınır. Hesap `exact_J.py` içinde tam rasyonel aritmetikle yapıldı, sayısal tanıma yok. Çıktı: 23/40, −22/15, 32/15, b* = 11/32, 2J/π = 31/48. ∎

## 2. Teorem 1 (üst sınır, koşulsuz)

**Teorem 1.** Erim 1 için limsup_{r→0} T*(r)/r ≤ 31/48.

Kanıt. b = 11/32, q = q_b, μ = ρ²/2 ve h_ρ = (ρ Re q, ρ Im q, p − μ) alalım. p = 2(1 − cos²(kx/2) cos²(ky/2)) olduğundan p ≥ 0, tek sıfırı k = 0, max p = 2. q'nun sıfırları sin kx = sin ky = 0 noktalarıdır (1 − b + b cos ≥ 1 − 2b > 0). k = 0 yakınında q = z + O(|z|³), p = |z|²/2 + O(|z|⁴).

Adım 1, gap. |h|² − μ² = ρ²(|q|² − p) + p². k = 0 yakınında |q|² − p = |z|²/2 + O(|z|⁴) ≥ 0. Uzakta p ≥ c > 0, dolayısıyla tüm torusta |q|² − p ≥ −K p² olacak bir K var. O halde ρ² ≤ 1/K için |h| ≥ μ, eşitlik k = 0'da. Yani min|h| = ρ²/2 tam olarak. max|h| = 2 + O(ρ²). Sonuç: r(ρ) = (ρ²/4)(1 + O(ρ²)), ρ'da sürekli ve sıfıra gidiyor, yani her küçük r değeri alınıyor.

Adım 2, Chern sayısı. n = −ẑ yalnız m = 0 ve h₃ < 0 olan noktalarda. q'nun dört sıfırından yalnız k = 0'da p − μ < 0. Orada Dm tersinir, yani −ẑ düzgün değer ve tek ön görüntüsü var: |deg n| = 1.

Adım 3, çekirdekte düzgün sınır. H₀ = |z|²/2 + μ olsun. |z| ≤ δ₀ ve küçük ρ için, O sabitleri ρ'dan bağımsız olmak üzere:

1. |h|² = 2μ|q|² + (p − μ)² = H₀² + O(H₀|z|⁴), yani |h| = H₀(1 + O(|z|²)).
2. D = |h| + p − μ = |z|² + O(H₀|z|²).
3. ∂_z|h| = (ρ² ∂_z|q|² + 2(p−μ) ∂_z p)/(2|h|) kullanılarak |h| N = D(|h| ∂_z q − q ∂_z p) − μ q ∂_z|q|².
4. |h| ∂_z q − q ∂_z p = μ + O(H₀|z|²) ve q ∂_z|q|² = |z|² + O(|z|⁴).
5. Çarpınca μ|z|² terimleri götürür: |h| N = O(H₀|z|⁴ + μH₀|z|²) = O(H₀²|z|²).

(Ö2)'ye koyunca z ≠ 0 için e ≤ C ρ² H₀⁴|z|⁴ / (H₀⁴|z|⁴) = C ρ² (z = 0'da D = 0 olduğundan (Ö2) 0/0 biçimindedir, e sürekli olduğundan sınır orada da geçerli). Yani |z| ≤ δ₀ diskinde e/ρ² düzgün sınırlı. Götürme, tam Belavin Polyakov çekirdeğinde N = 0 olmasının ifadesidir ve μ = ρ²/2 seçimini gerektirir.

Adım 4, dış bölge. |z| ≥ δ için p ≥ c_δ > 0, |h| → p, D → 2p, ∂D → 2∂p düzgün. (Ö2)'den e/ρ² → (1/2π)|∂_z(q/p)|² düzgün.

Adım 3 ve 4 birlikte: T(ρ)/ρ² → J/2π (iç diskin katkısı en çok Cπδ², δ keyfi). Adım 1 ile T(ρ)/r(ρ) → 2J/π = 31/48. ∎

Sayısal denetim (`check_proof.py`): ρ = 0.4, 0.2, 0.1, 0.05 için T/r = 0.6147, 0.6337, 0.6413, 0.6432; sup(e)/ρ² sabit kalıyor; min|h|/(ρ²/2) = 1.

## 3. Teorem 2 (alt sınır, yozlaşmamış diziler)

h_j derecesi en çok d, |deg n_j| = 1, max|h_j| = 1 (ölçekleme T ve r'yi değiştirmez), r_j → 0 olsun.

**Varsayım (H).** h_j → (0, 0, f) (katsayılarda), f ≥ 0, f'nin tek sıfırı k₀ ve Hess f(k₀) pozitif tanımlı. m_j = ρ_j q_j, ‖q_j‖ = 1, q_j → q yazıldığında Dq(k₀) (2×2 gerçek matris olarak) tersinir.

**Teorem 2.** (Aynı konumlu orbitaller.) (H) altında liminf T_j/r_j ≥ (a/(πℓ²)) J(q, f) ≥ 1/(πa) ≥ 2/(πd²). Burada Hess f(k₀) = a·I, |∂_z q(k₀)| = ℓ, J(q,f) = ∫|∂_z(q/f)|². İzotropi ve konformallik varsayım değil, sonuç.

Kanıt. liminf sonsuzsa bir şey yok. Değilse bir alt dizide T_j ≤ C r_j → 0 ve E_j = 4π(1 + T_j) sınırlı.

Adım 1, çekirdeğin yeri. deg ≠ 0 olduğundan n_j örten, yani m_j(k*_j) = 0 ve f_j(k*_j) < 0 olan bir nokta var (f_j, h_j'nin üçüncü bileşeni). f_j → f düzgün ve f yalnız k₀'da sıfır, dolayısıyla k*_j → k₀ ve q(k₀) = 0. Kapalı fonksiyon teoremiyle f_j'nin k₀ yakınında tek kritik noktası k_j var, yerel minimum. ν_j = −f_j(k_j) > 0, ν_j → 0. λ_j = √ν_j. f_j(k_j + λ_j κ)/ν_j = −1 + Q_j(κ)/2 + O(λ_j|κ|³), Q_j → Q = Hess f(k₀). {f_j < 0} ⊂ B(k_j, Cλ_j) olduğundan κ*_j = (k*_j − k_j)/λ_j sınırlı, alt dizide κ*_j → κ*.

Adım 2, büyütme. σ_j = ρ_j/√ν_j, L_j = Dq_j(k_j) → L = Dq(k₀). q_j(k*_j) = 0 olduğundan

ĥ_j(κ) = h_j(k_j + λ_j κ)/ν_j = ( σ_j [L_j(κ − κ*_j) + O(λ_j)], −1 + Q_j(κ)/2 + O(λ_j) ),

kompakt kümelerde C¹ düzgün. n̂_j = ĥ_j/|ĥ_j|. Konformal değişmezlikle n̂_j'nin B_R üzerindeki enerjisi en çok E_j, fazlalığı en çok 4πT_j → 0.

Adım 3, σ_j → 0 olamaz. Olsaydı n̂_j, {Q = 2} elipsinin içinde −ẑ'ye, dışında +ẑ'ye yerel düzgün yakınsardı. Elipse dik 2ε uzunluklu her doğru parçası boyunca n̂_j, π − o(1) açı döner, Cauchy Schwarz ile ∫|∂_ν n̂_j|² ≥ (π − o(1))²/(2ε). Elips boyunca integre edince enerji ≥ c/ε, ε → 0 ile E_j sınırını aşar. Çelişki.

Adım 4, σ_j → ∞ olamaz. Olsaydı ĥ_j/σ_j → (L(κ − κ*), 0) ve n̂_j → (cos φ, sin φ, 0), φ = arg L(κ − κ*), κ ≠ κ* için yerel C¹. Limitin fazlalığı sıfır olmalı: ∂_x n = ∓ n × ∂_y n. Ekvatora değer alan harita için sol taraf yatay, sağ taraf ẑ yönünde, yani ∇φ = 0. L tersinir olduğundan φ sabit değil. Çelişki.

Adım 5, σ_j → σ ∈ (0, ∞). Limit H(κ) = (σ L(κ − κ*), Q(κ)/2 − 1), ikinci dereceden polinom harita. H ≠ 0 olan açık yoğun kümede n = H/|H| sıfır fazlalıklı: ∂_x n ± n × ∂_y n = 0. H ile çarpıp düzenleyince

|H| (H × ∂_x H) = ∓ ( |H|² ∂_y H − (H·∂_y H) H ).

H × ∂_x H özdeş sıfır değil (L tersinir). Dolayısıyla |H| rasyonel bir fonksiyon, |H|² bir rasyonel fonksiyonun karesi, yani bir polinomun karesi: |H| = S, S ikinci dereceden. S = Q/2 + l(κ) + c yazalım (l doğrusal). O zaman

(S − Q/2 + 1)(S + Q/2 − 1) = σ² |L(κ − κ*)|².

Sağ taraf ikinci derece, sol tarafın ikinci çarpanı ikinci derece, yani ilk çarpan sabit: l = 0. (c + 1)(Q(κ) + c − 1) = σ²|L(κ − κ*)|². Sol tarafta doğrusal terim yok, sağ taraf κ*'da sıfır: κ* = 0, c = 1 ve

Q(κ) = (σ²/2) |Lκ|², |H| = Q/2 + 1.

ξ = σLκ/2 ile H = (2ξ, |ξ|² − 1), |H| = |ξ|² + 1: n, standart Belavin Polyakov haritasının κ ↦ ξ doğrusal dönüşümüyle bileşkesi. Stereografik koordinatı w = 1/ξ̄. (Ö1) yönelimiyle sıfır fazlalık ∂_κ w = 0 demek, yani ξ karmaşık doğrusal: Lκ = ℓ e^{iφ} κ. Buradan Q = (σ²ℓ²/2)|κ|², yani

a = σ²ℓ²/2, eşdeğer olarak ν_j = ρ_j² ℓ² / (2a) · (1 + o(1)).

Adım 6, gap üst sınırı. ĥ_j(0) → H(0) = (0, 0, −1), yani |h_j(k_j)| = ν_j(1 + o(1)). max|h_j| = 1 olduğundan r_j ≤ ν_j(1 + o(1)) = (ρ_j² ℓ²/2a)(1 + o(1)).

Adım 7, T alt sınırı. δ > 0 sabit. |k − k₀| ≥ δ üzerinde f ≥ c_δ > 0, Teorem 1 Adım 4'teki gibi e_j/ρ_j² → (1/2π)|∂_z(q/f)|² düzgün. e ≥ 0 olduğundan T_j ≥ (ρ_j²/2π) J_δ (1 − o(1)), J_δ = ∫_{|k−k₀|≥δ} |∂_z(q/f)|². Adım 6 ile liminf T_j/r_j ≥ (a/(πℓ²)) J_δ, her δ için, dolayısıyla J(q,f) = sup_δ J_δ için.

Adım 8, J alt sınırı. ζ = z − z₀. Adım 5'ten q = ℓe^{iφ}ζ + O(|ζ|²), f = (a/2)|ζ|²(1 + O(|ζ|)), yani u = q/f = c₀/ζ̄ + O(1), |c₀| = 2ℓ/a. Stokes: ∫_{|ζ|≥δ} ∂_z u d²k, |ζ| = δ çemberi üzerinde u dz̄ integralinin 1/2 katına eşit büyüklüktedir, bu da π|c₀| + O(δ). Cauchy Schwarz (alan 4π²): J_δ ≥ (π|c₀| − O(δ))²/(4π²), yani J(q,f) ≥ c₀²/4 = ℓ²/a². Sonuç: liminf T_j/r_j ≥ 1/(πa).

Adım 9, Bernstein. g(t) = f(k₀ + t·e_x) derecesi en çok d olan tek değişkenli trigonometrik polinom, 0 ≤ g ≤ 1 (f ≥ 0, max f ≤ 1), g''(0) = a. Bernstein eşitsizliği iki kez: |g''| ≤ d² ‖g − 1/2‖_∞ ≤ d²/2. Yani a ≤ d²/2 ve liminf T_j/r_j ≥ 2/(πd²). ∎

Sayısal denetim (`check_proof.py`, Adım 5): Hessian oranı 1:1.5 yapıldığında μ üzerinden en iyi T, ρ = 0.2, 0.1, 0.05 için 0.019, 0.016, 0.015. Dq konformallikten 1.5 kat saptırıldığında 0.043, 0.035, 0.033. İkisinde de T sıfıra gitmiyor. İzotrop durumda 0.0064, 0.0016, 0.0004 ve en iyi μ/ρ² = 0.5.

## 4. İki teoremin birlikte söylediği

1. Erim 1'de: limsup T*(r)/r ≤ 31/48 koşulsuz.
2. (H)'yi sağlayan her dizide liminf T/r ≥ (a/(πℓ²)) J(q,f). f = a·p, ℓ = 1 normalleştirmesiyle sağ taraf README'deki indirgenmiş fonksiyonel max(p)·J(q,p)/π. Yani (H) sınıfında eşlenmiş asimptotiğin alt yönü kanıtlı. Üst yön yalnız açık aile için kanıtlı. Teorem 1 Adım 3 pariteyi kullanıyor (q tek, p çift); bu simetriye sahip çiftlere aynı kanıt uygulanır, simetrisiz çiftlerde hata terimleri bir mertebe kötüleşir ve kanıt bu haliyle geçmez.
3. (H) sınıfında liminf ≥ 2/(πd²). Erim 1'de (H) dizileri üzerinden en iyi limit 0.63662 ile 0.645833 arasında.
4. Erim 2: indirgenmiş problemin eski sayısal minimumu (0.16085) ızgara hatasıydı, README'ye bakın. Kanıtlı olan: limsup T*/r ≤ 31/192 (çarpım ailesi, proof_general.md Bölüm 8).
5. (H)'nin gevşetilmiş hali ve yozlaşmış durumlar: [proof_general.md](proof_general.md). Orada bu dosya satır satır denetlendi, hata bulunmadı (iki modelin birbirini denetlemesi, dış uzman değil).

## 4b. Teorem 3: her erim için üst sınır

**Teorem 3.** Her d ≥ 1 için limsup_{r→0} T*_d(r)/r ≤ 31/(48 d²). Ayrıca (H) dizileri üzerinden liminf T/r'nin infimumu [2/(π d²), 31/(48 d²)] aralığındadır (aşağıdaki Sonuç), oran en çok 31π/96 = 1.0145. Gerçek T*_d için alt uç da kanıtlı: liminf T*_d(r)/r ≥ 2/(π d²), her dizi için (proof_unconditional.md, Teorem U).

Kanıt. g_ρ Teorem 1'in ailesi olsun (erim 1, p = 2 − (1+cos kx)(1+cos ky)/2). w = cos²(kx/2) cos²(ky/2), c = 2w − 1 yazılırsa p = 1 − c. Çarpan:

s_d(c) = (1 − T_d(c)) / (d² (1 − c)), T_d Chebyshev polinomu.

s_d, c'nin d−1 dereceli polinomudur, [−1, 1] üzerinde s_d ≥ 0, s_d(1) = T_d′(1)/d² = 1. w erim 1 olduğundan h = (s_d(c) + ε) g_ρ erim d'dir. ε = ρ²/(2 sin²(π/d)) alınır (d = 1'de çarpan 1'dir).

1. Çarpan pozitif olduğundan n = h/|h| ve dolayısıyla T, g_ρ'nunkiyle aynıdır: T/ρ² → 31/192.
2. Maksimum: |g_ρ| = p + O(ρ) düzgün, ve s_d · p = (1 − T_d(c))/d² ≤ 2/d², eşitlik T_d(c) = −1 noktalarında. Yani max|h| = 2/d² + O(ρ) (sonlu ρ'da 2/d²'yi aşabilir; eşitlik limit profili f = s_d p içindir). Bu, ∂²f(0) = 1 normalleştirmesinde Bernstein eşitsizliğinin izin verdiği en küçük değerdir.
3. Minimum: k = 0'da |h| = (1 + ε) ρ²/2. Başka yerde daha büyük olduğu üç bölgede görülür. Çekirdekte (|z| ≤ δ₀) s_d ≥ 1 − C|z|² ve |g_ρ| ≥ (|z|²/2 + μ)(1 − C|z|²), çarpım (1+ε)μ + |z|²(1/2 − O(μ + δ₀²)). s_d ≥ η olan dış bölgede |h| ≥ η (min p − μ) > (1+ε)μ (min, çekirdeğin dışında alınır). s_d < η olan bölge s_d'nin sıfırlarının yakınıdır, orada c ≤ cos(2π/d) + o(1) (o(1), η → 0 içindir: önce sabit d için η küçük, sonra ρ küçük seçilir), yani p ≥ 2 sin²(π/d) − o(1), ve |h| ≥ ε (p − μ) = ρ²(1 − o(1)) > (1+ε) ρ²/2.
4. r = (ρ² d²/4)(1 + o(1)), T/r → (31/192) · 4/d² = 31/(48 d²). ∎

**Sonuç ((H) içinde).** ε > 0 sabit tutulursa limit f_ε = (s_d + ε) p'nin tek sıfırı k = 0'dır, Hessian'ı (1+ε)·I, yani dizi (H)'yi sağlar. Aynı kanıtla (3. adımda dış bölgede |h| ≥ ε · min p yeter) T/r → (31/96) · max(f_ε)/(1+ε), ve max f_ε ≤ 2/d² + 2ε. ε → 0 ile (H) üzerindeki infimum en çok 31/(48 d²).

Sayısal (`cheb_family.py`, r kanıtlanan minimumdan hesaplanır, ızgara k = 0'ı içermediği için): T/r · d², ρ = 0.05, 0.025, 0.0125 sırasıyla. d = 2: 0.6457, 0.6457, 0.6458. d = 3: 0.6530, 0.6476, 0.6462. d = 4: 0.6649, 0.6505, 0.6470. d = 5: 0.7002, 0.6594, 0.6492. Limit 0.6458. Büyük d'de yakınsama yavaş, d = 5 için gösterilen bir eğilimdir.

Not. ε → 0 ailesinin limiti f = (1 − T_d(c))/d², d = 2'de iki sıfır doğrusu, d ≥ 3'te sıfır eğrileri taşır, yani (H) dışındadır. Bu ailenin d ≥ 2 için en iyi olduğu gösterilmedi: max f = 2/d² koşulu f'yi yalnız eksenler üzerinde belirler.

En iyilik sınaması (`cheb_opt.py`, erim 2, serbest 75 parametre, Chebyshev ailesinden başlatıldı, L = 512, 1024'te ölçüldü): r = 0.0192, 0.0099, 0.0049'da T/r = 0.16071, 0.16089, 0.16114. Değerler r küçüldükçe yükseliyor; r'de doğrusal dışdeğerleme 0.1614, √r'de 0.1617 veriyor, 31/192 = 0.16146 ile uyumlu. Yani sonlu r'de aileden yüzde 0.5 ile 2 daha iyi modeller var, ama limitte 31/192'nin altına inildiğine dair işaret yok. Bu bir kanıt değil, tek başlangıçlı yerel arama.

Aynı çarpan kaydırılmış orbitallere de uygulanır (n ve δ değişmez, T değişmez). d = 2, s = w ile: limsup T*/r ≤ M(A)(J_min(A) − 1)/π, M(A) = max(w · p_A). A = 0.6561, b = 0.311 tanığıyla sınır 1.957e-4 (`cheb_disp.py`), erim 1'deki 9.727e-4'ün beşte biri; A üzerinde en iyi olduğu gösterilmedi. M(A) kapalı: u = cos²(kx/2), v = cos²(ky/2) ile w p_A = uv[4A + (2 − 4A)(u + v) − 4(1 − A)uv]; A > 1/2'de sabit uv için maksimum u = v = t'dedir (u + v ≥ 2√(uv), katsayı negatif), t ise 8A + 6(2 − 4A)t − 16(1 − A)t² = 0'ın pozitif kökü. A = 0.6561'de t = 0.69388, M = 0.527485, eğim 1.95666e-4 (Codex hakem okuması, 2026-11-27). Aralık minimumu: çarpan w + ρ² alınır. kx = π doğrusunda p_A = 2A + 1 + (1 − 2A) cos ky ≥ 2 (A ≥ 1/2), ky = π için aynı; doğruların sabit bir komşuluğunda p_A > 3/2, orada |h| ≥ ρ²(3/2 − μ) > (1 + ρ²)μ. Orijin yakınında çekirdek tahmini (w = 1 + O(|k|²)) kesin artış verir, kalan kompakt bölgede w p_A'nın pozitif alt sınırı vardır. Yani minimum yalnız orijinde, değeri (1 + ρ²)ρ²/2. Doğrudan hesap: ρ = 0.05, 0.025, 0.0125'te T/r = 2.38e-4, 2.06e-4, 1.98e-4.

## 4c. Teorem 4: büyük erimde sabit 2/π'ye iner (2026-11-27)

Bu bölümde p₀ = 2 − (1+cos kx)(1+cos ky)/2 = 1 − c (Teorem 3'teki p). J(q) = ∫_{T²} |∂_z(q/p₀)|² d²k. Q_m: harmonikleri |rx|, |ry| ≤ m olan, tek (q(−k) = −q(k)), ∂_z q(0) = 1, ∂_z̄ q(0) = 0 koşullu karmaşık trigonometrik polinomlar. J_m = min_{Q_m} J. κ⁺_d = limsup_{r→0} T*_d(r)/r, κ⁻_d = liminf.

**Teorem 4.**
(a) Her q ∈ Q_m ve D ≥ 1 için h = (s_D(c) + ε)(ρ Re q, ρ Im q, p₀ − ρ²/2) ailesi, ε = ε_D(ρ) = ρ²/(2 sin²(π/D)) (D ≥ 2; D = 1'de çarpan 1) seçimiyle, erim d = m + D − 1'dedir ve T/r → 2J(q)/(π D²). (ε sabit tutulursa limit J(q) max((s_D+ε)p₀)/(π(1+ε)) olur, daha büyüktür.) J_m bir minimumdur: Q_m sonlu boyutlu afin uzay, J onun üzerinde bir karesel biçim. Dolayısıyla her 1 ≤ m ≤ d için κ⁺_d ≤ 2 J_m / (π (d − m + 1)²).
(b) J_m ≥ 1 ve J_m → 1 (m → ∞).
(c) lim_{d→∞} d² κ⁺_d = lim_{d→∞} d² κ⁻_d = 2/π.

Yani Teorem U'nun alt sınırı büyük erimde keskindir ve Chebyshev çarpanlı erim 1 ailesi (31/48) büyük d'de en iyi değildir.

Kanıt.

(a) Teorem 1'in kanıtı q hakkında yalnız şunları kullanır: q = z + O(|z|³) (tek olduğundan ikinci mertebe terim yok, birinci mertebe koşullardan z), ve k = 0'ın q'nun yalıtık sıfırı olması. Adım 1: k = 0 yakınında |q|² − p₀ = |z|²/2 + O(|z|⁴) ≥ 0, uzakta p₀ ≥ c > 0 olduğundan |q|² − p₀ ≥ −p₀ ≥ −p₀²/c; yani min|g_ρ| = ρ²/2, yalnız k = 0'da. Adım 2: küçük ρ için {p₀ < μ} içinde q'nun tek sıfırı k = 0, orada Dq tersinir, |deg| = 1. Adım 3 ve 4 değişmeden geçer. Sonuç T/ρ² → J(q)/2π. Çarpan kısmı Teorem 3'ün kanıtının aynısıdır (n ve T değişmez, max|h| → 2/D², min|h| = (1+ε)ρ²/2; kullanılan tahminler |g_ρ| ≥ (μ + |z|²/2)(1 − C|z|²) çekirdekte ve |g_ρ| = p₀ + O(ρ) dışarıda, ikisi de genel q için geçerli): r = (ρ²D²/4)(1 + o(1)), T/r → (J/2π)(4/D²). Harmonik derece: q en çok m, s_D(c) en çok D − 1, p₀ s_D(c) en çok D ≤ m + D − 1.

(b) Alt sınır: ∫_{T²} ∂_z(q/p₀) d²k = −2π (k = 0'daki 2/z̄ tekilliğinin kalıntısı, disp_theory.md Lemma 1) ve Cauchy Schwarz: J ≥ (2π)²/(4π²) = 1.

Üst sınır. ζ, 2πZ + 2πiZ örgüsünün Weierstrass zeta fonksiyonu olsun. Kare simetrisi (ζ(iz) = −iζ(z)) ve Legendre bağıntısıyla ζ(z + 2π) = ζ(z) + 1/2, ζ(z + 2πi) = ζ(z) − i/2. Dolayısıyla Z(z) = ζ(z) − z̄/(4π) çift periyodik, tek, örgü noktaları dışında gerçek analitik, ∂_z̄ Z = −1/(4π), ve Z = 1/z − z̄/(4π) + O(|z|³). φ = 2·conj(Z) alınırsa φ periyodik, tek, ∂_z φ = −1/(2π) sabit, φ = 2/z̄ − z/(2π) + O(|z|³). ψ = φ p₀ tanımlansın. O halde ∫|∂_z(ψ/p₀)|² = 4π² · (1/2π)² = 1.

ψ'nin düzgünlüğü: p₀ = |z|²/2 + p₄ + O(|z|⁶), p₄ dördüncü dereceden homojen. ψ = z + 2p₄/z̄ − z|z|²/(4π) + R₅, |D^j R₅| ≤ C|z|^{5−j} (j ≤ 3). 2p₄/z̄ üçüncü dereceden homojen, orijin dışında düzgün: ikinci türevleri birinci dereceden homojen, üçüncü türevleri sınırlı. Yani ψ ∈ C^{2,1}(T²), tek, ∂_z ψ(0) = 1, ∂_z̄ ψ(0) = 0.

Yaklaşım. σ_m ψ iki değişkenli Fejér ortalaması olsun: harmonikleri |rx|, |ry| ≤ m, tekliği korur, türevlerle değişir. D²ψ Lipschitz olduğundan σ_m D²ψ → D²ψ düzgün ve Lipschitz sabitleri düzgün sınırlı; aradeğerlemeyle ‖ψ − σ_m ψ‖_{C^{2,1/2}} → 0. e = ψ − σ_m ψ tek olduğundan e(0) = 0 ve D²e(0) = 0. Birinci türevler: α sin kx + β sin ky eklenerek ∂_z e(0) = ∂_z̄ e(0) = 0 yapılır (2×2 sistemin determinantı i/2 ≠ 0, |α| + |β| ≤ C‖e‖_{C¹}). Elde edilen q_m ∈ Q_m (m ≥ 1) ve ẽ = ψ − q_m için ε_m = ‖ẽ‖_{C^{2,1/2}} → 0, ẽ(0) = 0, Dẽ(0) = 0, D²ẽ(0) = 0. Buradan |D²ẽ| ≤ ε_m|k|^{1/2}, |Dẽ| ≤ ε_m|k|^{3/2}, |ẽ| ≤ ε_m|k|^{5/2}. p₀ ≥ c|k|² ve |∂_z p₀| ≤ C|k| (temel karede) ile

|∂_z(ẽ/p₀)| ≤ |∂_z ẽ|/p₀ + |ẽ||∂_z p₀|/p₀² ≤ C ε_m |k|^{−1/2},

ki L²'dedir: ‖∂_z(ẽ/p₀)‖_{L²} ≤ C ε_m. Üçgen eşitsizliği: J(q_m)^{1/2} ≤ 1 + C ε_m. Yani J_m → 1.

(c) Üst: ε > 0 için J_m ≤ 1 + ε olan m sabitlenir; (a)'dan d² κ⁺_d ≤ (2/π)(1 + ε)(d/(d − m + 1))² → (2/π)(1 + ε). Alt: Teorem U, d² κ⁻_d ≥ 2/π. ∎

Sayısal (`jm_range.py`, en küçük kareler, L = 384 ve 768 Richardson): J_1 = 1.01447263 (kesin değer 31π/96 = 1.01447263), J_2 = 1.003393, J_3 = 1.001412, J_4 = 1.000755, J_5 = 1.000467. J_m − 1 yaklaşık m^{−2.1} ile düşüyor. Doğrudan sınama (`jm_check.py`, ρ = 0.2, 0.1, 0.05'te T/ρ²): m = 2 için 0.15806, 0.15898, 0.15944 (limit J_2/2π = 0.15969), m = 1 için 0.15995, 0.16078, 0.16121 (limit 0.16146). J_m değerleri sayısaldır; kanıtlı olan (a), (b), (c). Bu bölümü ben yazdım, Codex hakem olarak okudu (2026-11-27): (b) ve (c) için "kanıtlı", (a) için ε seçiminin ifadeye yazılması istendi, yukarıda işlendi. Dış uzman okumadı.

Okunuşu. (1) Sabit d² κ_d, d = 1'deki [2/π, 31/48] aralığından d → ∞'da tam 2/π'ye iner. (2) Sonlu d'de bu aile 31/(48 d²)'yi ancak J_m/J_1 < ((d − m + 1)/d)² olunca geçer: m = 2 için d ≥ 183. Küçük ve orta d'de kanıtlı en iyi üst sınır hâlâ 31/(48 d²). J_m − 1 ≈ C m^{−2} sayısal hızıyla en iyi m ≈ d^{1/3} ve d² κ_d − 2/π = O(d^{−2/3}); bu hız kanıtlı değil. (3) p₀ sabit tutuldu; p de serbest bırakılırsa orta d'de daha iyi sınırlar çıkabilir, denenmedi.

## 5. Kanıtlanmayanlar

1. (H) dışındaki diziler. Kompaktlık her zaman bir h_∞ limiti verir, ama şu durumlar ele alınmadı: f'nin birden çok sıfırı, sıfır eğrileri (erim 1'de örnek (1 − cos kx)(1 − cos ky)), yüksek mertebeden sıfır, Dq(k₀) tekil, limitin (0,0,f) biçiminde olması. Beklenti bu durumlarda T/r'nin daha büyük, çoğunda sonsuz olması. Taslak yol: genel büyütme limitleri s·N biçiminde (s polinom, N Belavin Polyakov) sınıflanır, s sabit değilse dördüncü türev için Bernstein r'yi λ⁴ mertebesine iter. Bu yazılmadı ve denetlenmedi.
2. İndirgenmiş problemin erim 1'deki global minimumunun 31/48 olduğu. Sayısal tarama var (5268 nokta, altı başlangıç), kanıt yok. Dolayısıyla "limit = 31/48" hâlâ sayısal bir iddia, kanıtlanan aralık [2/π, 31/48] ve yalnız (H) sınıfında.
3. T*(r) = (31/48) r − O(r^{3/2}) içindeki düzeltme terimi sayısal.
4. Adım 8'de f'nin başka sıfırı olsaydı kalıntılar birbirini götürebilirdi ve J ≥ ℓ²/a² düşerdi. (H) bunu dışlıyor. Genel durumda ikinci sıfırın yakınındaki fazlalığın ayrıca alttan sınırlanması gerekir.
