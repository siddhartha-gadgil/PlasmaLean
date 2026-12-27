/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSide
public import PlasmaLean.Design.CircularMovingGraphWallTaylorMinimum
public import PlasmaLean.Design.CircularMovingGraphWallDefect

/-! # The least energy in the moving vacuum shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
open WallVacuum

variable {B V : Space → Space} {x : Space}

/-- The minimum is measured on the deformed domain. Competitors are
identified by the pulled-back flux, so the moments are taken on the
reference shell. -/
def MinimumAt (W D : Set Space) (V B : Space → Space) (r m : ℝ) : Prop :=
  ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + r • V y) ∧
    ContDiff ℝ 2 Φ ∧ ContDiff ℝ 2 Φ.symm ∧
    (∀ y, 0 < (fderiv ℝ Φ y).det) ∧ EqOn Φ id Wᶜ ∧ Φ '' W = W ∧
    ∃ z : ShellL2 D, Same D B z ∧ Load.energy (Φ '' D) (pushField Φ z) = m ∧
      ∀ y : ShellL2 D, Same D B y → y ≠ z → m < Load.energy (Φ '' D) (pushField Φ y)

private def line (V : Space → Space) : ℝ →ₗ[ℝ] (Space → Space) :=
  LinearMap.toSpanSingleton ℝ _ V

private theorem line_smooth (cv : ContDiff ℝ 2 V) :
    ContDiff ℝ 2 (fun p : ℝ × Space => line V p.1 p.2) :=
  contDiff_fst.smul (cv.comp contDiff_snd)

private theorem line_fix (V : Space → Space) (r : ℝ) (x : Space) (h : x ∉ tsupport V) :
    line V r x = 0 := by
  change r • V x = 0
  rw [image_eq_zero_of_notMem_tsupport h,smul_zero]

private theorem fixed_image {W : Set Space} {Ψ : Space ≃ₜ Space}
    (fix : EqOn Ψ id Wᶜ) : Ψ '' W = W := by
  ext x
  obtain ⟨z,rfl⟩ := Ψ.surjective x
  rw [Ψ.injective.mem_set_image]
  constructor
  · intro hz
    by_contra h
    have e : Ψ (Ψ z) = Ψ z := fix h
    exact h ((Ψ.injective e).symm ▸ hz)
  · intro h
    by_contra hz
    have e : Ψ z = z := fix hz
    exact hz (e ▸ h)


private theorem pushing {r : ℝ} {D : Set Space} {Φ : Space ≃ₜ Space}
    {A : ShellL2 D →L[ℝ] ShellL2 D} (md : MeasurableSet D)
    (eq : ∀ y, Φ y = y + line V r y) (c : ContDiff ℝ 2 Φ)
    (reg : ∀ x, (jac (line V) r x).IsInvertible ∧ 0 < (jac (line V) r x).det)
    (wt : FluxWeight (line V) r D A) (z : ShellL2 D) :
    Load.energy (Φ '' D) (pushField Φ z) = ⟪A z,z⟫ := by
  have h : ⇑(0 : ShellL2 D) =ᵐ[volume.restrict D] fluxPull (move (line V) r) 0 := by
    filter_upwards [Lp.coeFn_zero Space 2 (volume.restrict D)] with x hx
    exact hx.trans (by simp [fluxPull])
  have e := defect_integral (line V) r md (Φ := Φ) eq c reg wt h z
  simpa only [Load.energy,Pi.zero_apply,sub_zero] using! e

private theorem at_minimum {D W : Set Space} (md : MeasurableSet D)
    (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V) (s : tsupport V ⊆ W) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ (A : ShellL2 D →L[ℝ] ShellL2 D) (z : ShellL2 D),
      FluxWeight (line V) r D A → WeightedLeast D B A z →
      MinimumAt W D V B r ⟪A z,z⟫ := by
  filter_upwards [graph_diffeo (line V) kv.isCompact (line_fix V) (line_smooth cv),
    graph_orientation (line V) kv.isCompact (line_smooth cv) (line_fix V)] with r h reg
  intro A z wt lt
  obtain ⟨Φ,e,c,d⟩ := h
  have fix : EqOn Φ id Wᶜ := by
    intro x m
    rw [e,line_fix V _ _ (fun k => m (s k)),add_zero,id_eq]
  have pos (y) : 0 < (fderiv ℝ Φ y).det := by rw [funext e]; exact (reg y).2
  refine ⟨Φ,e,c,d,pos,fix,fixed_image fix,z,lt.1,pushing md e c reg wt z,?_⟩
  intro y sy ny
  rw [pushing md e c reg wt]
  exact lt.2.2 y sy ny

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

private theorem shell_energy {D : Set Space} (T : ShellL2 D) :
    Load.energy D T = ‖T‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Load.energy,real_inner_self_eq_norm_sq]

include u

theorem vacuum_path {f g : Label} {X Y : Space → Space} (cv : ContDiff ℝ 2 V)
    (d : WallMotion i o Ψ W f g X Y V) :
    let S := W \ core v.S v.w
    let B := H+v.correction.Y
    ∃ (T : ShellL2 S) (m : ℝ → ℝ), WallResponse v H W g T ∧ m 0 = Load.energy S B ∧
      (∀ᶠ r in 𝓝 0, MinimumAt W S V B r (m r)) ∧
      Tendsto (fun r => (m r - m 0 - 2*r*(∫ x in S, first V B 0 x))/r^2) (𝓝[≠] 0)
        (𝓝 ((∫ x in S, second V B 0 x) - Load.energy S (frozen V B) + Load.energy S T)) := by
  intro S B
  have kv : HasCompactSupport V :=
    u.wall.cp.of_isClosed_subset (isClosed_tsupport _) (d.supp.trans subset_closure)
  have idv : line V 1 = V := by
    change (1 : ℝ) • V = V
    exact one_smul ℝ V
  have dm : WallMotion i o Ψ W f g X Y (line V 1) := by rwa [idv]
  obtain ⟨b,q,A,z,e,h,w,resp,lim⟩ := motion_limit (line V) 1 u dm kv.isCompact
    (line_smooth cv) (line_fix V)
  let m r := ⟪A r (z r),z r⟫
  have m0 : m 0 = Load.energy S B := by
    unfold m
    rw [e,h,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq,← shell_energy]
    apply integral_congr_ae
    filter_upwards [b.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨_,m,resp,m0,?_,?_⟩
  · filter_upwards [w,at_minimum (B := B) (outer_side u).md cv kv d.supp] with r wr mr
    rw [smul_eq_mul,mul_one] at wr
    exact mr _ _ wr.1 wr.2.1
  · rw [m0,shell_energy]
    simpa only [idv] using! lim

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
