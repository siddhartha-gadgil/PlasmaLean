/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallCommon
public import PlasmaLean.Design.CircularMovingGraphWallSlipPath
public import PlasmaLean.Design.CircularMovingGraphWallSlide

/-! # Independent tangential motion in the inner energy expansion -/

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
variable {B V : Space → Space} {x : Space}

/-- A relative path on the fixed core. The magnetic and density
increments conserve the original pairing and the mass, and have the
frozen infinitesimal velocity Z. -/
structure Relative (D : Set Space) (B Z : Space → Space)
    (A : ℝ → Space → Space) (n : ℝ → Space → ℝ) : Prop where
  initial : EqOn (A 0) B D
  unit : EqOn (n 0) (fun _ => 1) D
  regular : ∃ s : ℝ, 0 < s ∧
    ContinuousOn (Function.uncurry (slipRate A)) (closedBall 0 s ×ˢ closure D) ∧
    ContinuousOn (Function.uncurry (slipRate n)) (closedBall 0 s ×ˢ closure D)
  magnetic : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, ⟪B x,A r x⟫) = (∫ x in D, ⟪B x,B x⟫)
  mass : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, n r x) = (∫ _ in D, (1:ℝ))
  field : EqOn (slipRate A 0) (frozen Z B) D
  density : EqOn (slipRate n 0) (fun x => -fieldDiv Z x) D

theorem Relative.first_mass {D : Set Space} {A : ℝ → Space → Space} {n : ℝ → Space → ℝ}
    {Z : Space → Space} (r : Relative D B Z A n) (s : Side D B) :
    (∀ᶠ t in 𝓝[≠] (0:ℝ), (∫ x in D, ⟪B x,slipRate A t x⟫) = 0) ∧
    ∀ᶠ t in 𝓝[≠] (0:ℝ), (∫ x in D, slipRate n t x) = 0 := by
  obtain ⟨_,p,c,d⟩ := r.regular
  have h : ∀ t, ∀ x ∈ D, n t x = 1 + t*slipRate n t x :=
    fun t x hx => by simpa only [r.unit hx,smul_eq_mul] using (slipRate_eq n t x).symm
  exact ⟨(slip_field_moment s.cp s.md p s.cont s.cont c r.initial r.magnetic).1,
    (slip_scalar_moment s.cp s.md p continuousOn_const d h r.mass).1⟩


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X : Space → Space} {L : ℝ → Space → Space} {n : ℝ → Space → ℝ}

theorem slide_split (v : TraceVacuum l j A M G F) (cv : ContDiff ℝ 1 V)
    (cx : ContDiff ℝ 1 X) (r : Relative (core v.R v.z) v.F (X-V) L n) :
    let I := core v.R v.z
    (∫ x in I, ‖slipRate L 0 x‖^2 + 2*⟪slipRate L 0 x,frozen V v.F x⟫) =
        Load.energy I (frozen X v.F) - Load.energy I (frozen V v.F) ∧
      (∫ x in I, (fieldDiv V x - slipRate n 0 x)^2) = (∫ x in I, fieldDiv X x ^ 2) := by
  intro I
  have m (Z) (c : ContDiff ℝ 1 Z) : IntegrableOn (fun x => ‖frozen Z v.F x‖^2) I volume :=
    (((slide_cont v c).1.norm.pow 2).integrableOn_compact v.dom.ci).mono_set subset_closure
  constructor
  · rw [Load.energy,Load.energy,← integral_sub (m X cx) (m V cv)]
    apply setIntegral_congr_fun v.dom.oi.measurableSet
    intro x hx
    dsimp only
    rw [r.field hx,slide_frozen_sub v cx cv (subset_closure hx),norm_sub_sq_real,inner_sub_left,
      real_inner_self_eq_norm_sq]
    ring
  apply setIntegral_congr_fun v.dom.oi.measurableSet
  intro x hx
  dsimp only
  simp only [r.density hx,slide_div_sub cx cv]
  ring

include u

theorem relative_core (cv : ContDiff ℝ 2 V) (cx : ContDiff ℝ 1 X) (t : Slide i Ψ (X-V))
    (r : Relative (core v.R v.z) v.F (X-V) L n) {γ : ℝ} (hg : 1 < γ) :
    RegionPath (core v.R v.z) V X v.F (μ*p) γ
      (fun a => ∫ x in core v.R v.z, relativeMaterial V (L a) (n a) (μ*p) γ a x) := by
  obtain ⟨_,pos,cl,cn⟩ := r.regular
  have c : ContDiff ℝ 1 V := cv.of_le (by norm_num)
  have s := inner_side v
  have zero : (∫ x in core v.R v.z, ⟪slipRate L 0 x,gradient (fun y => ⟪v.F y,V y⟫) x⟫) = 0 := by
    refine Eq.trans ?_ (slide_contraction u (cx.sub c) t c)
    apply setIntegral_congr_fun s.md
    intro x hx
    dsimp only
    rw [r.field hx]
    rfl
  have lim := slip_material_limit cv s.cp s.md v.coreVac.isOpen v.dom.first v.coreVac.contDiffOn
    s.curl s.div pos cl cn (μ*p) hg (r.first_mass s).1 (r.first_mass s).2 zero
  obtain ⟨x,y⟩ := slide_split v c cx r
  rw [x,y,show ∀ a b c : ℝ, a+(b-c) = a-c+b from fun _ _ _ => by ring] at lim
  refine lim.congr' ?_
  filter_upwards with a
  have eq : (∫ x in core v.R v.z, relativeMaterial V (L a) (n a) (μ*p) γ a x) =
      ∫ x in core v.R v.z, slipMaterial V v.F (slipRate L a) (slipRate n a) (μ*p) γ a x :=
    setIntegral_congr_fun s.md (relativeMaterial_eq V (μ*p) γ a r.initial r.unit)
  have e0 : (∫ x in core v.R v.z, relativeMaterial V (L 0) (n 0) (μ*p) γ 0 x) =
      ∫ x in core v.R v.z, material V v.F (μ*p) γ 0 x := by
    apply setIntegral_congr_fun s.md
    intro x hx
    simp only [relativeMaterial,material,r.initial hx,r.unit hx,Real.one_rpow,mul_one]
  rw [eq,e0]
  rfl

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
