import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Monoid

/-!
A polynomial welfare bound for robust envy-freeness.
The player and type sets are arbitrary finite types. All arithmetic is over ℝ.
-/
open Finset
noncomputable section
namespace Envy

variable {I K : Type} [Fintype I] [Fintype K]

section Paths
variable [DecidableEq I] (w : I → I → ℝ)

/-- A simple path, indexed by its first vertex, vertex set and weight. -/
inductive Route : I → Finset I → ℝ → Prop where
  | stop (i : I) : Route i {i} 0
  | step {i j : I} {S : Finset I} {c : ℝ} :
      Route j S c → i ∉ S → Route i (insert i S) (w i j + c)

lemma swap_cost (π : Equiv.Perm I) (i k : I) (hne : i ≠ k) :
    ∑ a, w a ((Equiv.swap i k).trans π a) =
      (∑ a, w a (π a)) + (w i (π k) - w i (π i)) + (w k (π i) - w k (π k)) := by
  calc
    _ = ∑ a, (w a (π a) + (if a = i then w i (π k) - w i (π i) else 0)
                      + (if a = k then w k (π i) - w k (π k) else 0)) := by
      apply sum_congr rfl
      intro a _
      by_cases ha : a = i
      · subst a; simp [hne]
      by_cases hb : a = k
      · subst a; simp [hne.symm]
      simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]
    _ = _ := by simp [sum_add_distrib]

/-- Closing a prefix at a repeated vertex gives a permutation fixing
all vertices outside the original route. -/
lemma split_route (diag : ∀ i, w i i = 0) {j : I} {S : Finset I} {c : ℝ}
    (h : Route w j S c) (i : I) (hi : i ∈ S) :
    ∃ T d, Route w i T d ∧ ∃ π : Equiv.Perm I, π i = j ∧
      (∀ a, a ∉ S → π a = a) ∧ ∑ a, w a (π a) = w i j + c - d := by
  induction h with
  | stop j =>
    have hij : i = j := mem_singleton.mp hi
    subst j
    exact ⟨_, _, Route.stop i, Equiv.refl _, rfl, fun _ _ => rfl, by simp [diag]⟩
  | @step k j S c h hk ih =>
    by_cases e : i = k
    · subst k
      exact ⟨_, _, Route.step h hk, Equiv.refl _, rfl, fun _ _ => rfl, by simp [diag]⟩
    obtain ⟨T, d, hd, π, hp, hf, hw⟩ := ih ((mem_insert.mp hi).resolve_left e)
    refine ⟨T, d, hd, (Equiv.swap i k).trans π, by simp [hf k hk], ?_, ?_⟩
    · intro a ha
      have hak : a ≠ k := fun eq => ha (mem_insert.mpr (.inl eq))
      have has : a ∉ S := fun m => ha (mem_insert.mpr (.inr m))
      have hai : a ≠ i := by
        intro u
        subst a
        exact has ((mem_insert.mp hi).resolve_left e)
      simp [Equiv.swap_apply_of_ne_of_ne hai hak, hf a has]
    · rw [swap_cost w π i k e, hw, hp, hf k hk, diag]
      ring

lemma potentials (diag : ∀ i, w i i = 0)
    (cycles : ∀ π : Equiv.Perm I, (∑ i, w i (π i)) ≤ 0)
    (B : I → ℝ) (bound : ∀ i j, w i j ≤ B i) :
    ∃ s : I → ℝ, (∀ i, 0 ≤ s i) ∧ (∀ i, s i ≤ ∑ a, B a) ∧
      ∀ i j, w i j + s j ≤ s i := by
  have hb (i : I) : 0 ≤ B i := (diag i) ▸ bound i i
  let A := fun i => {c | ∃ S, Route w i S c}
  have zero (i : I) : (0 : ℝ) ∈ A i := ⟨_, Route.stop i⟩
  have major (i : I) (c : ℝ) (hc : c ∈ A i) : c ≤ ∑ a, B a := by
    obtain ⟨S, hS⟩ := hc
    have aux : c ≤ ∑ a ∈ S, B a := by
      induction hS with
      | stop j => simpa using hb j
      | @step k j S c _ hk ih =>
        rw [sum_insert hk]
        exact add_le_add (bound k j) ih
    exact aux.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun a _ _ => hb a))
  have bdd (i : I) : BddAbove (A i) := ⟨_, fun c hc => major i c hc⟩
  refine ⟨fun i => sSup (A i), fun i => le_csSup (bdd i) (zero i),
    fun i => csSup_le ⟨0, zero i⟩ (major i), ?_⟩
  intro i j
  apply le_sub_iff_add_le'.mp
  apply csSup_le ⟨0, zero j⟩
  rintro c ⟨S, hc⟩
  apply le_sub_iff_add_le'.mpr
  by_cases hi : i ∈ S
  · obtain ⟨T, d, hd, π, _, _, hw⟩ := split_route w diag hc i hi
    have cyc := cycles π
    exact le_trans (by linarith : w i j + c ≤ d) (le_csSup (bdd i) ⟨T, hd⟩)
  · exact le_csSup (bdd i) ⟨_, Route.step hc hi⟩
end Paths

abbrev Table (I K : Type) := I → K → ℝ

def val (v X : Table I K) (i j : I) := ∑ k, v i k * X j k

def gap (v Y X : Table I K) (i j : I) := val v Y i i - val v X i j

def dist (X : Table I K) (i j : I) := ∑ k, |X i k - X j k|

def spread (X : Table I K) := ∑ i, ∑ j, dist X i j

def mix (X : Table I K) (π : Equiv.Perm I) : Table I K :=
  fun i k => (X i k + X (π i) k) / 2

omit [Fintype I] in
lemma cross (X : Table I K) (π : Equiv.Perm I) (i j : I) :
    2 * dist (mix X π) i j ≤ dist X i (π j) + dist X (π i) j := by
  unfold dist
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  have h := abs_add_le (X i k - X (π j) k) (X (π i) k - X j k)
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
  unfold mix
  rw [show 2 * ((X i k + X (π i) k) / 2 - (X j k + X (π j) k) / 2) =
      (X i k - X (π j) k) + (X (π i) k - X j k) by ring]
  exact h

/-- Use the crossed triangle inequality off the diagonal. On the
diagonal its entire right hand side can be saved. -/
theorem midpoint (X : Table I K) (π : Equiv.Perm I) :
    spread (mix X π) + (∑ i, dist X i (π i)) ≤ spread X := by
  classical
  have row (i : I) :
      2 * (∑ j, dist (mix X π) i j) + 2 * dist X i (π i) ≤
        (∑ j, dist X i j) + (∑ j, dist X (π i) j) := by
    calc
      _ = ∑ j, (2 * dist (mix X π) i j + if j = i then 2 * dist X i (π i) else 0) := by
        simp [sum_add_distrib, mul_sum]
      _ ≤ ∑ j, (dist X i (π j) + dist X (π i) j) := by
        apply sum_le_sum
        intro j _
        by_cases e : j = i
        · subst j
          have sym : dist X (π i) i = dist X i (π i) :=
            sum_congr rfl fun _ _ => abs_sub_comm _ _
          rw [sym, if_pos rfl, show dist (mix X π) i i = 0 by simp [dist]]
          linarith
        simpa [e] using cross X π i j
      _ = _ := by rw [sum_add_distrib, Equiv.sum_comp π (dist X i)]
  have h := sum_le_sum (s := univ) fun i _ => row i
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [Equiv.sum_comp π (fun a => ∑ j, dist X a j)] at h
  unfold spread
  linarith

def Valid (X : Table I K) : Prop :=
  X ∈ Set.Icc (0 : Table I K) 1 ∧ ∀ k, ∑ i, X i k = 1

def EF (v X : Table I K) : Prop := ∀ i j, val v X i j ≤ val v X i i

def domain (v Y : Table I K) : Set (Table I K) :=
  {X | Valid X ∧ ∀ i j, 0 ≤ gap v Y X i j}

def loss (v Y X : Table I K) := ∑ i, gap v Y X i i

def obj (v Y : Table I K) (r : ℝ) (X : Table I K) := loss v Y X + r * spread X

omit [Fintype I] [Fintype K] in
lemma continuous_entry (i : I) (k : K) : Continuous (fun X : Table I K => X i k) :=
  (continuous_apply k).comp (continuous_apply i)

omit [Fintype I] in
lemma continuous_gap (v Y : Table I K) (i j : I) :
    Continuous (fun X => gap v Y X i j) :=
  continuous_const.sub (continuous_finsetSum _ fun k _ =>
    continuous_const.mul (continuous_entry j k))

lemma optimum (v Y : Table I K) (r : ℝ) (hy : Valid Y) (he : EF v Y) :
    ∃ X ∈ domain v Y, ∀ Z ∈ domain v Y, obj v Y r X ≤ obj v Y r Z := by
  have closed : IsClosed (domain v Y) := by
    have hc : IsClosed {X : Table I K | ∀ k, ∑ i, X i k = 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_eq
        (continuous_finsetSum _ fun i _ => continuous_entry i k) continuous_const
    have hg : IsClosed {X | ∀ i j, 0 ≤ gap v Y X i j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const (continuous_gap v Y i j)
    exact (isClosed_Icc.inter hc).inter hg
  have hcomp : IsCompact (domain v Y) :=
    isCompact_Icc.of_isClosed_subset closed fun _ h => h.1.1
  have hf : Continuous (obj v Y r) := by
    unfold obj loss spread dist
    exact (continuous_finsetSum _ fun i _ => continuous_gap v Y i i).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
          ((continuous_entry i k).sub (continuous_entry j k)).abs))
  have mem : Y ∈ domain v Y := ⟨hy, fun i j => sub_nonneg.mpr (he i j)⟩
  obtain ⟨X, hx, hm⟩ := hcomp.exists_isMinOn ⟨Y, mem⟩ hf.continuousOn
  exact ⟨X, hx, fun _ hz => hm hz⟩

omit [Fintype I] in
lemma gap_mix (v Y X : Table I K) (π : Equiv.Perm I) (i j : I) :
    gap v Y (mix X π) i j = (gap v Y X i j + gap v Y X i (π j)) / 2 := by
  unfold gap val mix
  simp_rw [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  ring

lemma mix_mem {v Y X : Table I K} (hx : X ∈ domain v Y) (π : Equiv.Perm I) :
    mix X π ∈ domain v Y := by
  have lo (i : I) (k : K) : 0 ≤ X i k := hx.1.1.1 i k
  have up (i : I) (k : K) : X i k ≤ 1 := hx.1.1.2 i k
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i k
    change 0 ≤ (_ + _) / (2 : ℝ)
    linarith [lo i k, lo (π i) k]
  · intro i k
    change (_ + _) / (2 : ℝ) ≤ 1
    linarith [up i k, up (π i) k]
  · intro k
    unfold mix
    rw [← sum_div, sum_add_distrib, Equiv.sum_comp π (fun i => X i k), hx.1.2 k]
    norm_num
  · intro i j
    rw [gap_mix]
    exact div_nonneg (add_nonneg (hx.2 i j) (hx.2 i (π j))) (by norm_num)

def gain (v Y X : Table I K) (r : ℝ) (i j : I) :=
  gap v Y X i i - gap v Y X i j + r * dist X i j

lemma no_cycles {v Y X : Table I K} {r : ℝ} (hr : 0 ≤ r) (hx : X ∈ domain v Y)
    (hm : ∀ Z ∈ domain v Y, obj v Y r X ≤ obj v Y r Z) (π : Equiv.Perm I) :
    (∑ i, gain v Y X r i (π i)) ≤ 0 := by
  have h := hm _ (mix_mem hx π)
  have hd : 0 ≤ ∑ i, dist X i (π i) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hp := mul_le_mul_of_nonneg_left (midpoint X π) hr
  unfold gain
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  unfold obj loss at h
  simp only [gap_mix, ← sum_div, sum_add_distrib] at h
  linarith [mul_nonneg hr hd]

lemma dist_bound {X : Table I K} (hx : Valid X) (i j : I) :
    dist X i j ≤ (Fintype.card K : ℝ) := by
  have lo (a : I) (k : K) : 0 ≤ X a k := hx.1.1 a k
  have up (a : I) (k : K) : X a k ≤ 1 := hx.1.2 a k
  calc
    _ ≤ ∑ _k : K, (1 : ℝ) := by
      apply sum_le_sum
      intro k _
      exact abs_le.mpr ⟨by linarith [lo i k, up j k], by linarith [lo j k, up i k]⟩
    _ = _ := by simp

lemma spread_bound {X : Table I K} (hx : Valid X) :
    spread X ≤ 2 * (Fintype.card I : ℝ) * Fintype.card K := by
  have lo (i : I) (k : K) : 0 ≤ X i k := hx.1.1 i k
  have tot : (∑ i, ∑ k, X i k) = (Fintype.card K : ℝ) := by
    rw [sum_comm]
    simp [hx.2]
  calc
    _ ≤ ∑ i, ∑ j, ((∑ k, X i k) + ∑ k, X j k) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro k _
      exact abs_le.mpr ⟨by linarith [lo i k], by linarith [lo j k]⟩
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, tot]
      ring

lemma transfers {v Y : Table I K} {r : ℝ} (hr : 0 ≤ r) (hy : Valid Y) (he : EF v Y) :
    ∃ X ∈ domain v Y, ∃ s : I → ℝ, (∀ i, 0 ≤ s i) ∧
      loss v Y X ≤ 2 * r * Fintype.card I * Fintype.card K ∧
      (∑ i, s i) ≤ 3 * r * (Fintype.card I : ℝ)^2 * Fintype.card K ∧
      ∀ i j, gain v Y X r i j + s j ≤ s i := by
  classical
  obtain ⟨X,hx,hm⟩ := optimum v Y r hy he
  have h0 : loss v Y Y = 0 := by simp [loss, gap]
  have hp : 0 ≤ spread X :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hl : loss v Y X ≤ 2 * r * Fintype.card I * Fintype.card K := by
    have h := hm Y ⟨hy, fun i j => sub_nonneg.mpr (he i j)⟩
    unfold obj at h
    linarith [mul_nonneg hr hp, mul_le_mul_of_nonneg_left (spread_bound hy) hr]
  let B := fun i => gap v Y X i i + r * Fintype.card K
  have bound (i j : I) : gain v Y X r i j ≤ B i := by
    unfold gain B
    linarith [hx.2 i j, mul_le_mul_of_nonneg_left (dist_bound hx.1 i j) hr]
  have diag (i : I) : gain v Y X r i i = 0 := by simp [gain, dist]
  obtain ⟨s,hs,hsb,ht⟩ := potentials _ diag (no_cycles hr hx hm) B bound
  refine ⟨X, hx, s, hs, hl, ?_, ht⟩
  have ht' : ∑ i, B i ≤ 3 * r * Fintype.card I * Fintype.card K := by
    unfold B
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    unfold loss at hl
    linarith
  calc
    _ ≤ ∑ _i : I, 3 * r * Fintype.card I * Fintype.card K :=
      sum_le_sum fun i _ => (hsb i).trans ht'
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

def repair (X : Table I K) (s : I → ℝ) : Table I K :=
  fun i k => (X i k + s i) / (1 + ∑ a, s a)

def W (u X : Table I K) := ∑ i, val u X i i

lemma denom {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) : 0 < 1 + ∑ i, s i :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => hs i)

omit [Fintype K] in
lemma valid_repair {X : Table I K} {s : I → ℝ} (hx : Valid X) (hs : ∀ i, 0 ≤ s i) :
    Valid (repair X s) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i k
    exact div_nonneg (add_nonneg (hx.1.1 i k) (hs i)) (denom hs).le
  · intro i k
    have hi : s i ≤ ∑ j, s j := single_le_sum (f := s) (fun a _ => hs a) (mem_univ i)
    exact (div_le_iff₀ (denom hs)).mpr (by
      change X i k + s i ≤ (1 : ℝ) * (1 + ∑ j, s j)
      rw [one_mul]
      exact add_le_add (hx.1.2 i k) hi)
  · intro k
    unfold repair
    rw [← sum_div, sum_add_distrib, hx.2 k, div_self (denom hs).ne']

lemma val_repair (v X : Table I K) (s : I → ℝ) (i j : I) (hn : ∑ k, v i k = 1) :
    val v (repair X s) i j = (val v X i j + s j) / (1 + ∑ a, s a) := by
  unfold val repair
  simp_rw [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib, ← sum_mul, hn, one_mul]

def Close (u v : Table I K) (r : ℝ) : Prop := ∀ i k, |u i k - v i k| ≤ r

def mass (u : Table I K) (i : I) := ∑ k, u i k

def norm (u : Table I K) : Table I K := fun i k => u i k / mass u i

omit [Fintype I] in
lemma scale {u : Table I K} (hu : ∀ i, 0 < mass u i) (i : I) (k : K) :
    mass u i * norm u i k = u i k := mul_div_cancel₀ _ (hu i).ne'

omit [Fintype I] in
lemma scaled_val {u : Table I K} (hu : ∀ i, 0 < mass u i) (X : Table I K) (i j : I) :
    val u X i j = mass u i * val (norm u) X i j := by
  unfold val
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by rw [← mul_assoc, scale hu]

omit [Fintype I] in
lemma normalizeEF {u X : Table I K} (hu : ∀ i, 0 < mass u i) : EF (norm u) X ↔ EF u X := by
  unfold EF
  simp only [scaled_val hu X, mul_le_mul_iff_right₀ (hu _)]

omit [Fintype I] in
lemma norm_one {u : Table I K} (hu : ∀ i, 0 < mass u i) (i : I) :
    ∑ k, norm u i k = 1 := by
  unfold norm
  rw [← sum_div]
  exact div_self (hu i).ne'

lemma robust_repair {v Y X : Table I K} {s : I → ℝ} {r : ℝ} (hs : ∀ i, 0 ≤ s i)
    (ht : ∀ i j, gain v Y X r i j + s j ≤ s i)
    {q : Table I K} (hq : ∀ i, ∑ k, q i k = 1) (hc : Close q v r) :
    EF q (repair X s) := by
  intro i j
  rw [val_repair _ _ _ _ _ (hq i), val_repair _ _ _ _ _ (hq i), div_le_div_iff_of_pos_right (denom hs)]
  have h : val q X i j - val q X i i - (val v X i j - val v X i i) ≤ r * dist X i j := by
    unfold val dist
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro k _
    calc
      _ = (q i k - v i k) * (X j k - X i k) := by ring
      _ ≤ |(q i k - v i k) * (X j k - X i k)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, abs_sub_comm (X j k)]
        exact mul_le_mul_of_nonneg_right (hc i k) (abs_nonneg _)
  have g := ht i j
  unfold gain gap at g
  linarith

lemma W_upper {u X : Table I K} {b : ℝ} (hu : ∀ i k, u i k ≤ b) (hx : Valid X) :
    W u X ≤ (Fintype.card K : ℝ) * b := by
  unfold W val
  rw [sum_comm]
  calc
    _ ≤ ∑ _k : K, b := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ i, b * X i k := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hu i k) (hx.1.1 i k)
        _ = b := by rw [← mul_sum, hx.2, mul_one]
    _ = _ := by simp

lemma W_shift {u X v : Table I K} {e : ℝ} (hc : Close u v e) (hx : Valid X) :
    W u X - W v X ≤ (Fintype.card K : ℝ) * e := by
  have h : W u X - W v X = W (fun i k => u i k - v i k) X := by
    simp only [W, val, sub_mul, sum_sub_distrib]
  rw [h]
  exact W_upper (fun i k => (le_abs_self _).trans (hc i k)) hx

lemma W_after {u X : Table I K} {s : I → ℝ} (hu : ∀ i, 0 < mass u i) (hs : ∀ i, 0 ≤ s i) :
    W u X ≤ (1 + ∑ a, s a) * W u (repair X s) := by
  unfold W
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [scaled_val hu X, scaled_val hu (repair X s), val_repair _ _ _ _ _ (norm_one hu i),
      mul_left_comm, mul_div_cancel₀ _ (denom hs).ne']
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hs i)) (hu i).le

def factor (n m : ℝ) := (2 * n + 3 * n^2) * m

/-- A robust allocation for every envy-free benchmark, uniformly over
all valuations perturbing its normalized rows by at most r. -/
theorem robust {u Y : Table I K} {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hu : ∀ i, 0 < mass u i) (ub : ∀ i k, u i k ≤ b) (hy : Valid Y) (he : EF u Y) :
    ∃ A, Valid A ∧ (∀ q, (∀ i, ∑ k, q i k = 1) → Close q (norm u) r → EF q A) ∧
      W u Y - W u A ≤ (Fintype.card K : ℝ) * b * r * factor (Fintype.card I) (Fintype.card K) := by
  obtain ⟨X,hx,s,hs,hl,hb',ht⟩ := transfers hr hy ((normalizeEF hu).mpr he)
  have ha := valid_repair hx.1 hs
  refine ⟨_, ha, fun _ hq hc => robust_repair hs ht hq hc, ?_⟩
  let B := (Fintype.card K : ℝ) * b
  have bp : 0 ≤ B := by unfold B; positivity
  have ml (i : I) : mass u i ≤ B :=
    (sum_le_sum (s := univ) (fun k _ => ub i k)).trans (by simp [B])
  have h : W u Y - W u X ≤ B * loss (norm u) Y X := by
    unfold W loss
    rw [← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i _
    rw [scaled_val hu Y, scaled_val hu X, ← mul_sub]
    exact mul_le_mul_of_nonneg_right (ml i) (hx.2 i i)
  have h' := mul_le_mul_of_nonneg_left (W_upper ub ha) (sum_nonneg (s := univ) fun i _ => hs i)
  have a := mul_le_mul_of_nonneg_left hl bp
  have c := mul_le_mul_of_nonneg_left hb' bp
  have d := W_after (X := X) hu hs
  unfold B at h a c
  unfold factor
  linarith only [h, h', a, c, d]

def Box (u : Table I K) (a b : ℝ) := ∀ i k, a ≤ u i k ∧ u i k ≤ b

def feasible (p : Table I K) (a b e : ℝ) (X : Table I K) :=
  Valid X ∧ ∀ q, Box q a b → Close q p e → EF q X

omit [Fintype I] in
lemma lower {u : Table I K} {a b : ℝ} (hu : Box u a b) (i : I) :
    (Fintype.card K : ℝ) * a ≤ mass u i := by
  have h := sum_le_sum (s := univ) (fun k _ => (hu i k).1)
  simpa [mass] using h

omit [Fintype I] [Fintype K] in
lemma Close.rev {u v : Table I K} {e : ℝ} (h : Close u v e) : Close v u e := by
  intro i k
  rw [abs_sub_comm]
  exact h i k

omit [Fintype I] [Fintype K] in
lemma Close.both {u v p : Table I K} {e : ℝ} (hu : Close u p e) (hv : Close v p e) :
    Close u v (2 * e) := by
  intro i k
  have a := abs_le.mp (hu i k)
  have b := abs_le.mp (hv i k)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [Nonempty K]

omit [Fintype I] in
lemma mass_pos {u : Table I K} {a b : ℝ} (ha : 0 < a) (hu : Box u a b) (i : I) :
    0 < mass u i := lt_of_lt_of_le (by positivity) (lower hu i)

omit [Fintype I] in
lemma norm_close {u q : Table I K} {a b e r : ℝ} (ha : 0 < a) (he : 0 ≤ e)
    (hu : Box u a b) (hq : Box q a b) (h : Close q u (2 * e)) (hr : 0 ≤ r)
    (rad : 2 * e * (1 + b / a) ≤ (Fintype.card K : ℝ) * a * r) :
    Close (norm q) (norm u) r := by
  have up := mass_pos ha hu
  have qp := mass_pos ha hq
  intro i k
  have dn : |mass u i - mass q i| ≤ (Fintype.card K : ℝ) * (2 * e) := by
    unfold mass
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := univ) (fun t _ => h.rev i t)
  have nn : 0 ≤ norm u i k := div_nonneg (ha.le.trans (hu i k).1) (up i).le
  have hn : (Fintype.card K : ℝ) * norm u i k ≤ b / a := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (lower hu i) nn).trans
      (by rw [scale up]; exact (hu i k).2)
  apply (mul_le_mul_iff_right₀ (qp i)).mp
  calc
    _ = |(q i k - u i k) + (mass u i - mass q i) * norm u i k| := by
      conv_lhs => lhs; rw [← abs_of_pos (qp i)]
      rw [← abs_mul, mul_sub, scale qp, sub_mul, scale up]
      congr 1
      ring
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg nn]
      have m1 := mul_le_mul_of_nonneg_right dn nn
      have m2 := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 2 * e)
      have m3 := mul_le_mul_of_nonneg_right (lower hq i) hr
      linarith only [m1, m2, m3, h i k, rad]

/-- On any simultaneous entrywise confidence event, a maximizer of the
robust LP is fair at the truth and has polynomial per-period regret. -/
theorem commitment {u p Y Z : Table I K} {a b e r : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hu : Box u a b) (hc : Close u p e) (hy : Valid Y) (hef : EF u Y)
    (hz : feasible p a b e Z) (best : ∀ A, feasible p a b e A → W p A ≤ W p Z)
    (hr : 0 ≤ r) (rad : 2 * e * (1 + b / a) ≤ (Fintype.card K : ℝ) * a * r) :
    EF u Z ∧ W u Y - W u Z ≤
      (Fintype.card K : ℝ) * b * r * factor (Fintype.card I) (Fintype.card K) +
        2 * Fintype.card K * e := by
  obtain ⟨A,hA,cert,cost⟩ := robust hr hb (mass_pos ha hu) (fun i k => (hu i k).2) hy hef
  have fa : feasible p a b e A := by
    refine ⟨hA, ?_⟩
    intro q hq hqc
    have pos := mass_pos ha hq
    exact (normalizeEF pos).mp (cert (norm q) (norm_one pos)
      (norm_close ha he hu hq (hqc.both hc) hr rad))
  exact ⟨hz.2 u hu hc, by linarith only [cost, W_shift hc hA, W_shift hc.rev hz.1, best A fa]⟩


def coeff (n a b : ℝ) := 2 + 2 * (b/a) * (1+b/a) * (2*n+3*n^2)
def uniform : Table I K := fun _ _ => (1:ℝ) / Fintype.card I

variable [Nonempty I]

omit [Nonempty K] [Fintype K] in
lemma uniform_valid : Valid (uniform : Table I K) := by
  have hp : 0 < (Fintype.card I : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  refine ⟨⟨fun _ _ => div_nonneg zero_le_one hp.le, fun _ _ => ?_⟩, ?_⟩
  · exact (div_le_iff₀ hp).mpr (by simpa using h1)
  · intro k
    simp only [uniform, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']

omit [Nonempty K] in
theorem optimizer (p : Table I K) (a b e : ℝ) :
    ∃ Z, feasible p a b e Z ∧ ∀ A, feasible p a b e A → W p A ≤ W p Z := by
  let D : Set (Table I K) := {X | feasible p a b e X}
  have cont (q : Table I K) (i j : I) : Continuous (fun X => val q X i j) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_entry j k)
  have hc : IsClosed {X : Table I K | ∀ k, ∑ i, X i k = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq
      (continuous_finsetSum _ fun i _ => continuous_entry i k) continuous_const
  have he : IsClosed {X | ∀ q, Box q a b → Close q p e → EF q X} := by
    simp only [EF, Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (cont q i j) (cont q i i)
  have hd : IsClosed D := (isClosed_Icc.inter hc).inter he
  have hk : IsCompact D := isCompact_Icc.of_isClosed_subset hd fun _ h => h.1.1
  have hm : uniform ∈ D := ⟨uniform_valid, fun _ _ _ _ _ => le_rfl⟩
  have hw : Continuous (W p) := continuous_finsetSum _ fun i _ => cont p i i
  obtain ⟨Z, hz, ho⟩ := hk.exists_isMaxOn ⟨_, hm⟩ hw.continuousOn
  exact ⟨Z,hz,fun _ h => ho h⟩

/-- The decision is selected from the observed data before quantifying over
the unknown instance and the fair benchmark. -/
theorem decision (p : Table I K) {a b e : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    ∃ Z, feasible p a b e Z ∧ (∀ A, feasible p a b e A → W p A ≤ W p Z) ∧
      ∀ u Y, Box u a b → Close u p e → Valid Y → EF u Y →
        EF u Z ∧ W u Y - W u Z ≤ (Fintype.card K : ℝ) * coeff (Fintype.card I) a b * e := by
  obtain ⟨Z,hz,best⟩ := optimizer p a b e
  refine ⟨Z,hz,best,?_⟩
  intro u Y hu hc hy hef
  let m := (Fintype.card K : ℝ)
  have mp : 0 < m := by unfold m; positivity
  let r := 2 * e * (1 + b / a) / (m * a)
  have hr : 0 ≤ r := by unfold r; positivity
  have rad : 2 * e * (1 + b / a) ≤ m * a * r := by
    unfold r
    rw [mul_div_cancel₀ _ (mul_pos mp ha).ne']
  obtain ⟨hf,hw⟩ := commitment ha hb he hu hc hy hef hz best hr rad
  refine ⟨hf, hw.trans (le_of_eq ?_)⟩
  change m * b * r * factor (Fintype.card I) m + 2 * m * e = m * coeff (Fintype.card I) a b * e
  unfold r factor coeff
  field_simp
  ring

/-- Balancing exploration and commitment. L, H and F are specified through
the algebraic relations used in the bound, including the rounding interval. -/
lemma balance {c d n m L N T H F b e : ℝ} (hf : 0 < F) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (ht : 0 ≤ T) (hn : 0 ≤ N) (hnt : N ≤ T)
    (lo : F ≤ N) (hi : N ≤ F + 1) (hF : H*T^2 = F^3)
    (hH : 4*c^2*d^2*n*m*L ≤ b^2*H) (he : e^2*N = 4*d^2*n*m*L)
    {g z : ℝ} (hg : g ≤ m*b) (hz : z ≤ m*c*e) :
    N*g + (T-N)*z ≤ m*b*(1+2*F) := by
  have hsq : (T*(c*e))^2 * F ≤ (b*F)^2 * F := by
    calc
      _ ≤ (T*(c*e))^2 * N := mul_le_mul_of_nonneg_left lo (sq_nonneg _)
      _ = 4*c^2*d^2*n*m*L*T^2 := by
        rw [show (T*(c*e))^2 * N = c^2*(e^2*N)*T^2 by ring, he]
        ring
      _ ≤ b^2*H*T^2 := mul_le_mul_of_nonneg_right hH (sq_nonneg _)
      _ = _ := by rw [mul_assoc, hF]; ring
  have hsq' := (mul_le_mul_iff_left₀ hf).mp hsq
  have hg' : T*(c*e) ≤ b*F := by
    by_contra! h
    nlinarith only [hsq', mul_nonneg hb hf.le, h]
  have hz' : (T-N)*z ≤ m*(b*F) := by
    by_cases h : 0 ≤ z
    · calc
        _ ≤ T*z := mul_le_mul_of_nonneg_right (sub_le_self _ hn) h
        _ ≤ T*(m*c*e) := mul_le_mul_of_nonneg_left hz ht
        _ = m*(T*(c*e)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hg' hm
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hnt) (le_of_not_ge h)).trans
        (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hg hn,
    mul_le_mul_of_nonneg_right hi (mul_nonneg hm hb), hz']

omit [Nonempty I] [Nonempty K] in
lemma trivial_loss {u X Y : Table I K} {a b : ℝ} (ha : 0 < a) (hu : Box u a b)
    (hx : Valid X) (hy : Valid Y) :
    W u Y - W u X ≤ (Fintype.card K : ℝ)*b := by
  have h : 0 ≤ W u X :=
    sum_nonneg fun i _ => sum_nonneg fun k _ =>
      mul_nonneg (ha.le.trans (hu i k).1) (hx.1.1 i k)
  exact (sub_le_self _ h).trans (W_upper (fun i k => (hu i k).2) hy)

/-- The two phases, in unscaled welfare units. This includes the case of
pure exploration. The schedule and the radius use real variables to
represent the counts and exponents, with the required identities explicit.
The probability of the confidence event is treated in the paper. -/
theorem two_phase (p : Table I K) {a b d e L N T H F : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (he : 0 ≤ e) (ht : 0 ≤ T) (hn : 0 ≤ N)
    (hnt : N ≤ T) (hf : 0 < F) (hi : N ≤ F + 1)
    (lo : N < T → F ≤ N) (hF : H*T^2 = F^3)
    (hH : 4*(coeff (Fintype.card I) a b)^2*d^2*Fintype.card I*Fintype.card K*L ≤ b^2*H)
    (rad : N < T → e^2*N = 4*d^2*Fintype.card I*Fintype.card K*L) :
    ∃ Z : Table I K, Valid (uniform : Table I K) ∧ Valid Z ∧
      (N < T → feasible p a b e Z ∧ ∀ A, feasible p a b e A → W p A ≤ W p Z) ∧
      ∀ u Y : Table I K, Box u a b → (N < T → Close u p e) → Valid Y → EF u Y →
        EF u uniform ∧ EF u Z ∧
        N*(W u Y - W u uniform) + (T-N)*(W u Y - W u Z) ≤
          (Fintype.card K : ℝ)*b*min T (1+2*F) := by
  have hm : (0 : ℝ) ≤ Fintype.card K := by positivity
  have hU : Valid (uniform : Table I K) := uniform_valid
  have fair (u : Table I K) : EF u uniform := fun _ _ => le_rfl
  by_cases h : N < T
  · obtain ⟨Z, hz, best, cert⟩ := decision p ha hb he
    refine ⟨Z,hU,hz.1,fun _ => ⟨hz,best⟩,?_⟩
    intro u Y hu hc hy heY
    obtain ⟨hfair, hreg⟩ := cert u Y hu (hc h) hy heY
    have hg := trivial_loss ha hu hU hy
    have hz' := trivial_loss ha hu hz.1 hy
    refine ⟨fair u, hfair, ?_⟩
    rcases le_total T (1+2*F) with ht'|ht'
    · rw [min_eq_left ht']
      linarith only [mul_le_mul_of_nonneg_left hg hn,
        mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hnt)]
    · rw [min_eq_right ht']
      exact balance hf hb hm ht hn hnt (lo h) hi hF hH (rad h) hg hreg
  · refine ⟨uniform,hU,hU,fun q => (h q).elim,?_⟩
    intro u Y hu _ hy _
    refine ⟨fair u, fair u, ?_⟩
    have eq : N = T := le_antisymm hnt (le_of_not_gt h)
    rw [min_eq_left (by linarith : T ≤ 1+2*F)]
    linarith only [mul_le_mul_of_nonneg_left (trivial_loss ha hu hU hy) ht]

end Envy

#print axioms Envy.midpoint
#print axioms Envy.potentials
#print axioms Envy.transfers
#print axioms Envy.robust
#print axioms Envy.commitment
#print axioms Envy.optimizer
#print axioms Envy.decision
#print axioms Envy.balance
#print axioms Envy.two_phase
