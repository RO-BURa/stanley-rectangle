/- Open squares and a separating line for two disjoint ones.
The first part (up to `mem_scaled`) is taken from RO-BURa/erdos106-f5, `lean/F5/Statement.lean` (CC BY 4.0). -/
import Stanley.Chain
import Mathlib.Analysis.LocallyConvex.Separation
namespace Stanley

/-- The open square with centre `(x, y)`, side `s` and sides parallel to the unit vectors `(c, n)` and `(-n, c)`. -/
def openSquare (x y s c n : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - x) * c + (p.2 - y) * n| < s / 2 ∧ |(p.2 - y) * c - (p.1 - x) * n| < s / 2}

theorem openSquare_open (x y s c n : ℝ) : IsOpen (openSquare x y s c n) := by
  unfold openSquare
  exact IsOpen.and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)

theorem openSquare_convex (x y s c n : ℝ) : Convex ℝ (openSquare x y s c n) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨p1, p2⟩ := hp; obtain ⟨q1, q2⟩ := hq
  rw [abs_lt] at p1 p2 q1 q2
  have hb' : b = 1 - a := by linarith
  subst hb'
  have key : ∀ P Q M : ℝ, P < M → Q < M → a * P + (1 - a) * Q < M := by
    intro P Q M h1 h2
    rcases ha.lt_or_eq with g | g
    · have := mul_lt_mul_of_pos_left h1 g; have := mul_le_mul_of_nonneg_left h2.le hb; linarith
    · rw [← g]; linarith
  refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> constructor
  · have := key _ _ _ (show -((p.1 - x) * c + (p.2 - y) * n) < s / 2 by linarith) (show -((q.1 - x) * c + (q.2 - y) * n) < s / 2 by linarith); linarith
  · have := key _ _ _ p1.2 q1.2; linarith
  · have := key _ _ _ (show -((p.2 - y) * c - (p.1 - x) * n) < s / 2 by linarith) (show -((q.2 - y) * c - (q.1 - x) * n) < s / 2 by linarith); linarith
  · have := key _ _ _ p2.2 q2.2; linarith

/-- the direction may be turned by a right angle until both coordinates are nonnegative -/
theorem fold (x y s c n : ℝ) (h : c ^ 2 + n ^ 2 = 1) :
    ∃ c' n', 0 ≤ c' ∧ 0 ≤ n' ∧ c' ^ 2 + n' ^ 2 = 1 ∧ openSquare x y s c n = openSquare x y s c' n' := by
  have turn : ∀ c n : ℝ, openSquare x y s c n = openSquare x y s n (-c) := by
    intro c n
    ext p
    unfold openSquare
    simp only [Set.mem_ofPred_eq]
    have e1 : (p.1 - x) * n + (p.2 - y) * -c = -((p.2 - y) * c - (p.1 - x) * n) := by ring
    have e2 : (p.2 - y) * n - (p.1 - x) * -c = (p.1 - x) * c + (p.2 - y) * n := by ring
    rw [e1, e2, abs_neg]; exact and_comm
  rcases le_total 0 c with hc | hc <;> rcases le_total 0 n with hn | hn
  · exact ⟨c, n, hc, hn, h, rfl⟩
  · refine ⟨-n, c, by linarith, hc, by linarith, ?_⟩
    rw [turn c n, turn n (-c), turn (-c) (-n), neg_neg]
  · exact ⟨n, -c, hn, by linarith, by linarith, turn c n⟩
  · refine ⟨-c, -n, by linarith, by linarith, by linarith, ?_⟩
    rw [turn c n, turn n (-c)]

theorem limit {A B M : ℝ} (h : ∀ t : ℝ, 0 < t → t < 1 → A + t * B ≤ M) : A + B ≤ M := by
  by_contra g; rw [not_le] at g
  rcases le_total B 0 with hB | hB
  · have := h (1/2) (by norm_num) (by norm_num); linarith
  · have hd : 0 < A + B - M := by linarith
    have hq : 0 < 2 * (B + (A + B - M)) := by linarith
    obtain ⟨r, hr⟩ : ∃ r, r = (A + B - M) / (2 * (B + (A + B - M))) := ⟨_, rfl⟩
    have r0 : 0 < r := by rw [hr]; exact div_pos hd hq
    have r1 : r ≤ 1/2 := by rw [hr, div_le_iff₀ hq]; linarith
    have e : r * (2 * (B + (A + B - M))) = A + B - M := by rw [hr]; field_simp
    have := h (1 - r) (by linarith) (by linarith)
    have := mul_pos r0 hd
    linarith

/-- the four vertices, scaled towards the centre, lie in the open square -/
theorem mem_scaled {x y s c n t a b : ℝ} (hs : 0 < s) (h : c ^ 2 + n ^ 2 = 1) (t0 : 0 < t) (t1 : t < 1) (ha : |a| = 1) (hb : |b| = 1) :
    (x + t * (s / 2 * (a * c - b * n)), y + t * (s / 2 * (a * n + b * c))) ∈ openSquare x y s c n := by
  have e1 : (x + t * (s / 2 * (a * c - b * n)) - x) * c + (y + t * (s / 2 * (a * n + b * c)) - y) * n = t * (s / 2) * a := by
    have : (x + t * (s / 2 * (a * c - b * n)) - x) * c + (y + t * (s / 2 * (a * n + b * c)) - y) * n = t * (s / 2) * a * (c ^ 2 + n ^ 2) := by ring
    rw [this, h, mul_one]
  have e2 : (y + t * (s / 2 * (a * n + b * c)) - y) * c - (x + t * (s / 2 * (a * c - b * n)) - x) * n = t * (s / 2) * b := by
    have : (y + t * (s / 2 * (a * n + b * c)) - y) * c - (x + t * (s / 2 * (a * c - b * n)) - x) * n = t * (s / 2) * b * (c ^ 2 + n ^ 2) := by ring
    rw [this, h, mul_one]
  have p : 0 < t * (s / 2) := by positivity
  have q : t * (s / 2) < s / 2 := by have := mul_lt_mul_of_pos_right t1 (show 0 < s / 2 by linarith); linarith
  refine ⟨?_, ?_⟩
  · show |_| < _
    rw [e1, abs_mul, ha, abs_of_pos p]; linarith
  · show |_| < _
    rw [e2, abs_mul, hb, abs_of_pos p]; linarith


def Sq.set (S : Sq) : Set (ℝ × ℝ) := openSquare S.x S.y S.s S.c S.m

theorem in_of_inside {S : Sq} {L : ℝ} (h : ∀ p ∈ S.set, 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) : S.In L := by
  have one : |(1:ℝ)| = 1 := abs_one
  have mone : |(-1:ℝ)| = 1 := by rw [abs_neg, abs_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := limit (A := -S.x) (B := S.s / 2 * (S.c + S.m)) (M := 0) (fun t t0 t1 => by
      have := (h _ (mem_scaled S.s_pos S.unit t0 t1 mone one)).1; simp only at this; linarith)
    linarith
  · have := limit (A := S.x) (B := S.s / 2 * (S.c + S.m)) (M := L) (fun t t0 t1 => by
      have := (h _ (mem_scaled S.s_pos S.unit t0 t1 one mone)).2.1; simp only at this; linarith)
    linarith
  · have := limit (A := -S.y) (B := S.s / 2 * (S.c + S.m)) (M := 0) (fun t t0 t1 => by
      have := (h _ (mem_scaled S.s_pos S.unit t0 t1 mone mone)).2.2.1; simp only at this; linarith)
    linarith
  · have := limit (A := S.y) (B := S.s / 2 * (S.c + S.m)) (M := 1) (fun t t0 t1 => by
      have := (h _ (mem_scaled S.s_pos S.unit t0 t1 one one)).2.2.2; simp only at this; linarith)
    linarith

/-- signs realizing `|p| + |q|` -/
theorem sign_abs (p : ℝ) : ∃ a : ℝ, |a| = 1 ∧ a * p = |p| := by
  rcases le_total 0 p with h | h
  · exact ⟨1, abs_one, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by rw [abs_neg, abs_one], by rw [abs_of_nonpos h]; ring⟩

/-- width along `(α, β)` -/
def wid (S : Sq) (α β : ℝ) : ℝ := |α * S.c + β * S.m| + |β * S.c - α * S.m|

theorem separate {S R : Sq} (h : Disjoint S.set R.set) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ S.s * wid S α β / 2 + R.s * wid R α β / 2 ≤ α * (R.x - S.x) + β * (R.y - S.y) := by
  obtain ⟨f, u, hf, hg⟩ := geometric_hahn_banach_open_open (openSquare_convex S.x S.y S.s S.c S.m) (openSquare_open _ _ _ _ _)
    (openSquare_convex R.x R.y R.s R.c R.m) (openSquare_open _ _ _ _ _) h
  have lin : ∀ p : ℝ × ℝ, f p = f (1, 0) * p.1 + f (0, 1) * p.2 := by
    intro p
    have : p = p.1 • ((1:ℝ), (0:ℝ)) + p.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]; ring
  have cen : ∀ S : Sq, (S.x, S.y) ∈ openSquare S.x S.y S.s S.c S.m := by
    intro S; have := S.s_pos; unfold openSquare; simp; linarith
  refine ⟨f (1, 0), f (0, 1), ?_, ?_⟩
  · by_contra q
    rw [not_or, not_not, not_not] at q
    have a1 := hf _ (cen S); have a2 := hg _ (cen R)
    rw [lin, q.1, q.2] at a1 a2
    linarith
  · obtain ⟨a, ha, ea⟩ := sign_abs (f (1, 0) * S.c + f (0, 1) * S.m)
    obtain ⟨b, hb, eb⟩ := sign_abs (f (0, 1) * S.c - f (1, 0) * S.m)
    obtain ⟨a', ha', ea'⟩ := sign_abs (f (1, 0) * R.c + f (0, 1) * R.m)
    obtain ⟨b', hb', eb'⟩ := sign_abs (f (0, 1) * R.c - f (1, 0) * R.m)
    have up := limit (A := f (1, 0) * S.x + f (0, 1) * S.y) (B := S.s / 2 * wid S (f (1, 0)) (f (0, 1))) (M := u)
      (fun t t0 t1 => by
        have := hf _ (mem_scaled S.s_pos S.unit t0 t1 ha hb)
        rw [lin] at this; simp only at this
        unfold wid; rw [← ea, ← eb]; linarith)
    have lo := limit (A := -(f (1, 0) * R.x + f (0, 1) * R.y)) (B := R.s / 2 * wid R (f (1, 0)) (f (0, 1))) (M := -u)
      (fun t t0 t1 => by
        have := hg _ (mem_scaled R.s_pos R.unit t0 t1 (show |(-a')| = 1 by rwa [abs_neg]) (show |(-b')| = 1 by rwa [abs_neg]))
        rw [lin] at this; simp only at this
        unfold wid; rw [← ea', ← eb']; linarith)
    linarith

theorem wid_scale (S : Sq) {α : ℝ} (β : ℝ) (h : α ≠ 0) : wid S α β = |α| * rho S.c S.m (β / α) := by
  unfold wid rho
  rw [mul_add, ← abs_mul, ← abs_mul]
  congr 2 <;> field_simp

/-- two disjoint squares in a strip of height 1 with sides adding to more than 1 are ordered -/
theorem ordered {S R : Sq} {L : ℝ} (hS : S.In L) (hR : R.In L) (h : Disjoint S.set R.set) (big : 1 < S.s + R.s) :
    Before S R ∨ Before R S := by
  obtain ⟨α, β, ne, hh⟩ := separate h
  rcases lt_trichotomy α 0 with g | g | g
  · right
    refine ⟨β / α, ?_⟩
    rw [wid_scale S β g.ne, wid_scale R β g.ne, abs_of_neg g] at hh
    have e : α * (R.x - S.x) + β * (R.y - S.y) = -α * ((S.x - R.x) + β / α * (S.y - R.y)) := by field_simp [g.ne]; ring
    rw [e] at hh
    refine le_of_mul_le_mul_left ?_ (neg_pos.mpr g)
    linarith
  · exfalso
    subst g
    have hb : β ≠ 0 := by simpa using ne
    have w : ∀ Q : Sq, wid Q 0 β = |β| * (Q.c + Q.m) := by
      intro Q; unfold wid
      rw [zero_mul, zero_mul, zero_add, sub_zero, abs_mul, abs_mul, abs_of_nonneg Q.c_nonneg, abs_of_nonneg Q.m_nonneg]; ring
    rw [w, w, zero_mul, zero_add] at hh
    have b0 := abs_pos.mpr hb
    have u1 := u_ge S.c_nonneg S.m_nonneg S.unit
    have u2 := u_ge R.c_nonneg R.m_nonneg R.unit
    have k1 := mul_le_mul_of_nonneg_left u1 S.s_pos.le
    have k2 := mul_le_mul_of_nonneg_left u2 R.s_pos.le
    have d : |R.y - S.y| ≤ 1 - (S.s * (S.c + S.m) + R.s * (R.c + R.m)) / 2 := by
      rw [abs_le]; constructor <;> linarith [hS.bot, hS.top, hR.bot, hR.top]
    have : β * (R.y - S.y) ≤ |β| * |R.y - S.y| := by rw [← abs_mul]; exact le_abs_self _
    have := mul_le_mul_of_nonneg_left d b0.le
    have : 0 < |β| * (S.s * (S.c + S.m) + R.s * (R.c + R.m) - 1) := mul_pos b0 (by linarith)
    nlinarith
  · left
    refine ⟨β / α, ?_⟩
    rw [wid_scale S β g.ne', wid_scale R β g.ne', abs_of_pos g] at hh
    have e : α * (R.x - S.x) + β * (R.y - S.y) = α * ((R.x - S.x) + β / α * (R.y - S.y)) := by field_simp
    rw [e] at hh
    refine le_of_mul_le_mul_left ?_ g
    linarith
end Stanley
