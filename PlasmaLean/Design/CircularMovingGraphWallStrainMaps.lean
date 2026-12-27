/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallStrain

/-! # Linear physical strain maps at a conducting wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

abbrev Core (v : TraceVacuum l j A B G F) := core v.R v.z
abbrev Middle (v : TraceVacuum l j A B G F) := core v.S v.w \ core v.R v.z

variable {P : Set Space}

theorem cp_middle (v : TraceVacuum l j A B G F) : IsCompact (closure (Middle v)) :=
  v.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)

theorem inc_middle (v : TraceVacuum l j A B G F) :
    closure (Middle v) ⊆ closure (core v.S v.w) \ core v.R v.z :=
  closure_minimal (fun _ z => ⟨subset_closure z.1,z.2⟩) (isClosed_closure.sdiff v.dom.oi)

theorem mem {E : Type} [NormedAddCommGroup E] {X : Space → E}
    (cp : IsCompact (closure P)) (c : Continuous X) : MemLp X 2 (volume.restrict P) :=
  (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
    (((c.norm.pow 2).continuousOn.integrableOn_compact cp).mono_set subset_closure)

def left : Motion i o Ψ →ₗ[ℝ] (Space → Space) := ⟨⟨X,fun _ _ => rfl⟩,fun _ _ => rfl⟩
def right : Motion i o Ψ →ₗ[ℝ] (Space → Space) := ⟨⟨Y,fun _ _ => rfl⟩,fun _ _ => rfl⟩

variable (v) (i o Ψ)

def plasmaX : Motion i o Ψ →ₗ[ℝ] ShellL2 (Core v) where
  toFun a := (mem v.dom.ci (valid a).cx.continuous).toLp _
  map_add' a z := (mem v.dom.ci (valid a).cx.continuous).toLp_add
    (mem v.dom.ci (valid z).cx.continuous)
  map_smul' c a := MemLp.toLp_const_smul c (mem v.dom.ci (valid a).cx.continuous)

def plasmaY : Motion i o Ψ →ₗ[ℝ] ShellL2 (Middle v) where
  toFun a := (mem (cp_middle v) (valid a).cy.continuous).toLp _
  map_add' a z := (mem (cp_middle v) (valid a).cy.continuous).toLp_add
    (mem (cp_middle v) (valid z).cy.continuous)
  map_smul' c a := MemLp.toLp_const_smul c (mem (cp_middle v) (valid a).cy.continuous)

variable {i o Ψ}

def compress (cp : IsCompact (closure P)) (L : Motion i o Ψ →ₗ[ℝ] (Space → Space))
    (c : ∀ a, ContDiff ℝ 1 (L a)) : Motion i o Ψ →ₗ[ℝ] L2box P ℝ where
  toFun a := (mem cp (continuous_fieldDiv (c a))).toLp _
  map_add' a z := by
    have e : fieldDiv (L (a+z)) = fieldDiv (L a) + fieldDiv (L z) := by
      rw [map_add]
      funext x
      simp [fieldDiv,divOp,fderiv_add ((c a).differentiable one_ne_zero x)
        ((c z).differentiable one_ne_zero x),Finset.sum_add_distrib]
    refine Eq.trans ?_ ((mem cp (continuous_fieldDiv (c a))).toLp_add
      (mem cp (continuous_fieldDiv (c z))))
    exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun e))
  map_smul' r a := by
    have e : fieldDiv (L (r • a)) = r • fieldDiv (L a) := by
      rw [map_smul]
      funext x
      simp [fieldDiv,divOp,fderiv_const_smul ((c a).differentiable one_ne_zero x),Finset.mul_sum]
    refine Eq.trans ?_ (MemLp.toLp_const_smul r (mem cp (continuous_fieldDiv (c a))))
    exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun e))


def induced (cp : IsCompact (closure P)) (md : MeasurableSet P)
    {Ω : Set Space} (op : IsOpen Ω) (sub : closure P ⊆ Ω)
    {B : Space → Space} (cb : ContDiffOn ℝ 1 B Ω)
    (L : Motion i o Ψ →ₗ[ℝ] (Space → Space))
    (c : ∀ a, ContDiff ℝ 1 (L a)) : Motion i o Ψ →ₗ[ℝ] ShellL2 P where
  toFun a := (frozen_local_mem cp op sub (c a) cb).toLp _
  map_add' a z := by
    obtain ⟨G,cg,_,_,e⟩ := frozen_extension cp op sub (by norm_num) cb
    refine Eq.trans ?_ ((frozen_local_mem cp op sub (c a) cb).toLp_add
      (frozen_local_mem cp op sub (c z) cb))
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem md] with x hx
    rw [Pi.add_apply,← e _ (subset_closure hx),← e (L a) (subset_closure hx),
      ← e (L z) (subset_closure hx),map_add,frozen_add (c a) (c z) cg,Pi.add_apply]
  map_smul' r a := by
    obtain ⟨G,cg,_,_,e⟩ := frozen_extension cp op sub (by norm_num) cb
    refine Eq.trans ?_ (MemLp.toLp_const_smul r (frozen_local_mem cp op sub (c a) cb))
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem md] with x hx
    rw [Pi.smul_apply,← e _ (subset_closure hx),← e (L a) (subset_closure hx),
      map_smul,frozen_smul r (c a) cg,Pi.smul_apply]

variable (i o Ψ)

def Q₁ : Motion i o Ψ →ₗ[ℝ] ShellL2 (Core v) :=
  induced v.dom.ci v.dom.oi.measurableSet v.coreVac.isOpen v.dom.first v.coreVac.contDiffOn
    left (fun a => (valid a).cx)

def Q₂ : Motion i o Ψ →ₗ[ℝ] ShellL2 (Middle v) :=
  induced (cp_middle v) (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet)
    v.shellVac.isOpen ((inc_middle v).trans v.dom.middle) v.shellVac.contDiffOn
    right (fun a => (valid a).cy)

def div₁ : Motion i o Ψ →ₗ[ℝ] L2box (Core v) ℝ :=
  compress v.dom.ci left (fun a => (valid a).cx)

def div₂ : Motion i o Ψ →ₗ[ℝ] L2box (Middle v) ℝ :=
  compress (cp_middle v) right (fun a => (valid a).cy)

def mass (ρ σ : ℝ) : Motion i o Ψ →ₗ[ℝ] Dilation.KineticSpace v :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toLinearEquiv.toLinearMap.comp
    ((√ρ • plasmaX i o Ψ v).prod (√σ • plasmaY i o Ψ v))

theorem lp_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Space → E} (m : MemLp f 2 (volume.restrict P)) :
    ‖m.toLp f‖^2 = ∫ y in P, ‖f y‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with y hy
  rw [hy,real_inner_self_eq_norm_sq]

theorem mag_norm (a : Motion i o Ψ) :
    ‖Q₁ i o Ψ v a‖^2 + ‖Q₂ i o Ψ v a‖^2 + ‖responseMap u a‖^2 =
      wallMagnetic v W (X a) (Y a) (responseMap u a) := by
  unfold wallMagnetic Load.energy
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact lp_norm (frozen_local_mem v.dom.ci v.coreVac.isOpen v.dom.first
      (valid a).cx v.coreVac.contDiffOn)
  · exact lp_norm (frozen_local_mem (cp_middle v) v.shellVac.isOpen
      ((inc_middle v).trans v.dom.middle) (valid a).cy v.shellVac.contDiffOn)
  · rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp

theorem div_norm (a : Motion i o Ψ) (γ p q : ℝ) :
    γ*p*‖div₁ i o Ψ v a‖^2 + γ*q*‖div₂ i o Ψ v a‖^2 = wallCompression v (X a) (Y a) γ p q := by
  have l := lp_norm (mem v.dom.ci (continuous_fieldDiv (valid a).cx))
  have r := lp_norm (mem (cp_middle v) (continuous_fieldDiv (valid a).cy))
  simp only [Real.norm_eq_abs,sq_abs] at l r
  exact congrArg₂ (· + ·) (congrArg (γ*p*·) l) (congrArg (γ*q*·) r)

end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
