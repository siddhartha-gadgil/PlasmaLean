/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniqueDifferential

/-! # Excluding transverse chords at a corner -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


variable {ι : ℝ} {Q : ℝ × ℝ →L[ℝ] ℝ}

def Transverse (ι ε : ℝ) (v : ℝ × ℝ) : Prop :=
  ε*|v.2| ≤ |v.1-ι*v.2|

theorem Transverse.neg (h : Transverse ι ε q) : Transverse ι ε (-q) := by
  unfold Transverse
  rw [Prod.fst_neg,Prod.snd_neg,abs_neg,mul_neg,neg_sub_neg,abs_sub_comm]
  exact h

private theorem transverse_gap (ne : ∀ v : ℝ × ℝ, v ≠ 0 → Transverse ι ε v → P v ≠ Q v) :
    ∃ d : ℝ, 0 < d ∧ ∀ v, v ≠ 0 → Transverse ι ε v → d*‖v‖ ≤ |P v-Q v| := by
  have cl : IsClosed {v | Transverse ι ε v} :=
    isClosed_le (continuous_const.mul continuous_snd.abs)
      (continuous_fst.sub (continuous_const.mul continuous_snd)).abs
  have cp := (isCompact_sphere (0 : ℝ × ℝ) 1).inter_right cl
  have mem : ((1,0) : ℝ × ℝ) ∈ Metric.sphere (0 : ℝ × ℝ) 1 ∩ {v | Transverse ι ε v} :=
    ⟨by simp [Prod.norm_def],by simp [Transverse]⟩
  obtain ⟨u,hu,b⟩ := cp.exists_isMinOn ⟨_,mem⟩ (P.continuous.sub Q.continuous).abs.continuousOn
  have nu : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu.1
  refine ⟨|P u-Q u|,abs_pos.mpr (sub_ne_zero.mpr
    (ne u (norm_ne_zero_iff.mp (by simp [nu])) hu.2)),?_⟩
  intro v nv tv
  have pv := norm_pos_iff.mpr nv
  have tr : Transverse ι ε (‖v‖⁻¹ • v) := by
    unfold Transverse at tv ⊢
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_left_comm ι ‖v‖⁻¹,← mul_sub,
      abs_mul,abs_of_pos (inv_pos.mpr pv)]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left tv (by positivity)
  have e := b (a := ‖v‖⁻¹ • v)
    ⟨by rw [Metric.mem_sphere,dist_zero_right]; exact norm_smul_inv_norm (𝕜 := ℝ) nv,tr⟩
  change |P u-Q u| ≤ |P (‖v‖⁻¹ • v)-Q (‖v‖⁻¹ • v)| at e
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr pv),
    le_inv_mul_iff₀ pv,mul_comm] at e
  exact e

theorem corner_peak (s : Set (ℝ × ℝ →L[ℝ] ℝ)) (dense : Dense s)
    (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R) (lf : LipschitzWith L F)
    (p : Reachable F q P) (g : Reachable F q Q)
    (ne : ∀ v : ℝ × ℝ, v ≠ 0 → Transverse ι ε v → P v ≠ Q v) :
    ∃ J ∈ s, ∀ᶠ y in 𝓝 q, y ≠ q → Transverse ι ε (y-q) → F y-J y < F q-J q := by
  obtain ⟨d,dp,b⟩ := transverse_gap ne
  let M := (1/2:ℝ) • (P+Q)
  have ep : 0 < d/8 := by positivity
  obtain ⟨J,hj,js⟩ := Metric.dense_iff.mp dense M (d/8) ep
  have l : ‖J-M‖ < d/8 := by simpa [Metric.mem_ball,dist_eq_norm] using hj
  have t : Tendsto (fun y => y-q) (𝓝 q) (𝓝 0) := by
    simpa using! (continuous_id.sub (continuous_const (y := q))).tendsto q
  refine ⟨J,js,?_⟩
  filter_upwards [t.eventually (p.upper h pd pr lf ep),t.eventually (g.upper h pd pr lf ep)]
    with y a c
  intro ny tr
  have n := sub_ne_zero.mpr ny
  have e := ((J-M).le_opNorm (y-q)).trans (mul_le_mul_of_nonneg_right l.le (norm_nonneg _))
  rw [sub_apply,Real.norm_eq_abs,abs_le] at e
  simp only [add_sub_cancel] at a c
  have m : M (y-q) = 1/2*(P (y-q)+Q (y-q)) := by simp [M,mul_add]
  have j := map_sub J y q
  have pos := mul_pos dp (norm_pos_iff.mpr n)
  rcases le_abs.mp (b _ n tr) with d₁|d₂ <;> linarith [e.1]

end PlasmaLean.Circular.Construction.Flow
