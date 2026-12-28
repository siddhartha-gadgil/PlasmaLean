/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedTensorRay
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionFields

/-! # Transverse integrals of spacetime tests in an arbitrary sheet frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet
variable (c : Coordinates) {ψ : ℝ × Space → ℝ}

def slice (z : ℝ × ℝ) (v : Cone.Tangent) : ℝ × Space := (z.1,c.point v z.2)
def project (x : ℝ × Space) := (x.1,c.axial x.2)
def transverse (x : ℝ × Space) := c.plane x.2
def marginal (ψ : ℝ × Space → ℝ) (z : ℝ × ℝ) := ∫ v, ψ (slice c z v)
def component (ψ : ℝ × Space → ℝ) (d : ℝ × Space) (x : ℝ × Space) :=
  fderiv ℝ ψ x d
def direction (d : ℝ × Space) := (d.1,c.O d.2 2)

theorem slice_cont : Continuous (Function.uncurry (slice c)) := by
  have a : Continuous (Function.uncurry stack) :=
    Lateral.split.symm.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ Cone.Tangent ℝ).symm.continuous
  exact continuous_fst.fst.prodMk ((c.O.symm.continuous.comp
    (a.comp (continuous_snd.prodMk continuous_fst.snd))).add continuous_const)

theorem transverse_cont : Continuous (transverse c) :=
  ((WithLp.continuous_fst _ _ _).comp Lateral.split.continuous).comp
    (c.O.continuous.comp (continuous_snd.sub continuous_const))

theorem project_cont : Continuous (project c) := by
  unfold project Coordinates.axial
  fun_prop

theorem slice_proj (z : ℝ × ℝ) (v : Cone.Tangent) :
    project c (slice c z v) = z ∧ transverse c (slice c z v) = v := by
  simp [project,transverse,slice,Coordinates.point,Coordinates.plane,Coordinates.axial,
    lateral_stack,stack_axis]

theorem component_cont (s : ContDiff ℝ 1 ψ) (d : ℝ × Space) :
    Continuous (component ψ d) :=
  (s.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem component_compact (k : HasCompactSupport ψ) (d : ℝ × Space) :
    HasCompactSupport (component ψ d) := by
  apply HasCompactSupport.intro k.isCompact
  intro x h
  have e := image_eq_zero_of_notMem_tsupport (f:=fderiv ℝ ψ)
    (fun a => h (tsupport_fderiv_subset ℝ a))
  rw [component,e]; rfl

theorem marginal_cont (s : Continuous ψ) (k : HasCompactSupport ψ) :
    Continuous (marginal c ψ) := by
  let K := transverse c '' tsupport ψ
  have j : IsCompact K := k.isCompact.image (transverse_cont c)
  have u : marginal c ψ = fun z => ∫ v in K, ψ (slice c z v) := by
    funext z
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hv ⟨_,h,(slice_proj c z v).2⟩
  rw [u]
  have h : Continuous (Function.uncurry (fun z v => ψ (slice c z v))) := s.comp (slice_cont c)
  exact continuous_parametric_integral_of_continuous h j

theorem marginal_window (k : HasCompactSupport ψ) (t : ℝ) :
    Line.Window t (Function.curry (marginal c ψ)) := by
  obtain ⟨R,b⟩ := k.isCompact.exists_bound_of_continuousOn (project_cont c).snd.continuousOn
  refine ⟨R,?_⟩
  intro s _ x p
  have e (v : Cone.Tangent) : ψ (slice c (s,x) v) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have l := b _ h
    rw [(slice_proj c (s,x) v).1,Real.norm_eq_abs] at l
    exact p.not_ge l
  simp only [Function.curry,marginal,e,integral_zero]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
