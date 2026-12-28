/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedBalance
public import PlasmaLean.Design.CircularMovingGraphRelRetardedWork
public import PlasmaLean.Design.CircularMovingGraphRelRetardedAngularNormal

/-! # The inverse-square angular price of light probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

variable {m α : Fin 6 → ℝ} {b : Symbol} {K : Space → ℝ}
    {t L : ℝ} {c : Retarded.Profile} {D : Set Space} {rate : Fin 6 → ℝ → ℝ}

def price (α : Fin 6 → ℝ) (i : Fin 6) (p : Space) :=
  if 0 < α i then 1 / ‖p‖^2 else 0

theorem price_nonneg (α : Fin 6 → ℝ) (i : Fin 6) (p : Space) :
    0 ≤ price α i p := by unfold price; split <;> positivity

def cost (α : Fin 6 → ℝ) (F Q : Slots ℝ) (G : Slots Space) (t : ℝ) (i : Fin 6) (y : XP) :=
  |F i y| + (t-y.1.fst) * (‖G i y‖ + |F i y| * price α i y.2 + |Q i y|)

theorem normal_lap (pm : ∀ i, 0 < m i) (e : Smooth b)
    (sg : Sample.Singular L rate) (off : ∀ i, α i ≤ 0 → ∀ r > 0, rate i r = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i (w : Ray) (p : Space), p ∈ closedBall 0 L → p ≠ 0 →
      |rate i ‖p‖ * AngleTest.lap (Retarded.normal m b i w) p| ≤ A * price α i p := by
  obtain ⟨A,pa,r⟩ := normal_operator pm e sg
  refine ⟨A,pa,?_⟩
  intro i w p hp np
  unfold price
  split
  · obtain ⟨M,_,h⟩ := sg i
    have a := (h p (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hp).trans_lt (lt_add_one L))) np).1
    have j : ContDiff ℝ 2 (fun p : Space => ((w:Space),p)) := contDiff_const.prodMk contDiff_id
    have c : ContDiff ℝ 2 (Retarded.normal m b i w) :=
      by simpa only [Function.comp_def,Function.uncurry] using (Retarded.normal_smooth pm e i).comp j
    apply le_of_tendsto (AngleTest.pointwise c p a).abs
    filter_upwards [self_mem_nhdsWithin] with δ pd
    exact (r i w p hp np δ pd).trans_eq (by ring)
  · rename_i n
    rw [off i (le_of_not_gt n) _ (norm_pos_iff.mpr np),zero_mul,abs_zero,mul_zero]

theorem residue_bound (pm : ∀ i, 0 < m i) (e : Smooth b) (cc : ∀ i, Continuous (c i))
    (sg : Sample.Singular L rate) (off : ∀ i, α i ≤ 0 → ∀ r > 0, rate i r = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (F Q : Slots ℝ) (G : Slots Space) (t : ℝ) (w : Ray)
      (i : Fin 6) (y : XP), y.1.fst ≤ t → y.2 ∈ closedBall 0 L → y.2 ≠ 0 →
      |residue m rate F Q G c b t w i y| ≤ A * cost α F Q G t i y := by
  obtain ⟨B,pb,bn⟩ := normal_bounds pm e cc L
  obtain ⟨C,pc,cb⟩ := Retarded.tangent_bounds pm e L
  obtain ⟨J,pj,jb⟩ := normal_lap pm e sg off
  let A := B+B+C+J
  refine ⟨A,by unfold A; positivity,?_⟩
  intro F Q G t w i y hy hp np
  obtain ⟨d,n,l⟩ := bn i w y.2 hp
  have g := (cb i y.2 (mem_closedBall_zero_iff.mp hp) w).2
  have u := jb i w y.2 hp np
  have le : B ≤ A := by unfold A; linarith
  have ak : |c i y.2 + Retarded.normal m b i w y.2 - kappa (tangent m b i y.2) w| ≤ A :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans (add_le_add d n)) g |>.trans
      (le_add_of_nonneg_right pj))
  have af := ((fderiv ℝ (Retarded.normal m b i w) y.2).le_opNorm (G i y)).trans
    (mul_le_mul_of_nonneg_right (l.trans le) (norm_nonneg _))
  rw [Real.norm_eq_abs] at af
  have ja : J ≤ A := by unfold A; linarith
  unfold residue cost
  dsimp only
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hy)]
  have ang := (abs_mul (F i y) _).trans_le
    (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_right ja (price_nonneg ..)))
      (abs_nonneg _))
  have src := (abs_mul (Q i y) _).trans_le
    (mul_le_mul_of_nonneg_left (n.trans le) (abs_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left ak (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add af ang)) src)) (sub_nonneg.mpr hy))).trans ?_
  exact le_of_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
