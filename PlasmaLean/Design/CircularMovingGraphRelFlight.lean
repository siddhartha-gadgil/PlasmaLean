/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.Analysis.ODE.VariationalEquation
public import PlasmaLean.Design.CircularMovingGraphVelocityAverage
public import PlasmaLean.Design.CircularGlobalODE
public import Mathlib.LinearAlgebra.Trace

/-! # Nonautonomous Liouville theorem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight
open Set MeasureTheory

open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Globally spatially Lipschitz, divergence-free driving field. -/
structure Driver (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] where
  v : ℝ → E → E
  K : ℝ≥0
  time : ∀ x, Continuous (fun t => v t x)
  lip : ∀ t, LipschitzWith K (v t)
  diff : ∀ t, Differentiable ℝ (v t)
  joint : Continuous (fun p : ℝ × E => fderiv ℝ (v p.1) p.2)
  trace : ∀ t x, LinearMap.trace ℝ E (fderiv ℝ (v t) x).toLinearMap = 0

namespace Driver

variable (d : Driver E) [CompleteSpace E]

def run (s t : ℝ) (x : E) := ODE.nonautonomousSolution d.v d.time d.lip s x t

@[simp] theorem start (s : ℝ) (x : E) : d.run s s x = x :=
  ODE.nonautonomousSolution_self _ _ _ _ _

@[simp] theorem compose (r s t : ℝ) (x : E) :
    d.run s t (d.run r s x) = d.run r t x :=
  ODE.nonautonomousSolution_trans _ _ _ _ _ _ _

theorem ode (s t : ℝ) (x : E) :
    HasDerivAt (fun u => d.run s u x) (d.v t (d.run s t x)) t :=
  ODE.hasDerivAt_nonautonomousSolution _ _ _ _ _ _

theorem smooth :
    ContDiff ℝ 1 (fun p : ℝ × E × ℝ => d.run p.1 p.2.2 p.2.1) :=
  ODE.contDiff_one_nonautonomousSolution d.time d.lip d.diff d.joint

theorem differentiable (s t : ℝ) : Differentiable ℝ (d.run s t) :=
  ODE.differentiable_nonautonomousSolution d.time d.lip d.diff d.joint s t

theorem causal (d' : Driver E) {s t : ℝ} (h : EqOn d.v d'.v (uIcc s t)) (x : E) :
    d.run s t x = d'.run s t x :=
  ODE.nonautonomousSolution_eq_of_eqOn d.time d'.time d.lip d'.lip h x

theorem jac (s t : ℝ) (x : E) : (fderiv ℝ (d.run s t) x).det = 1 := by
  let J := fun u => fderiv ℝ (d.run s u) x
  let A := fun u => fderiv ℝ (d.v u) (d.run s u x)
  have ode (u : ℝ) : HasDerivAt J ((A u).comp (J u)) u :=
    ODE.hasDerivAt_fderiv_nonautonomousSolution d.time d.lip d.diff d.joint s x u
  let b := Module.finBasis ℝ E
  let M (L : E →L[ℝ] E) := LinearMap.toMatrix b b L.toLinearMap
  have h (t : ℝ) :
      HasDerivAt (fun s => (M (J s)).det) 0 t := by
    have a := ode t
    have trM : ∑ i, M (A t) i i = 0 := by
      have z := d.trace t (d.run s t x)
      rw [LinearMap.trace_eq_matrix_trace _ b] at z
      exact z
    rw [← zero_mul (M (J t)).det,← trM]
    apply Liouville.jacobi (A := M (A t)) (J := fun u => M (J u))
    intro i j
    have d := a.clm_apply (hasDerivAt_const t (b j))
    rw [map_zero,add_zero] at d
    have p := (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
    unfold M
    rw [← LinearMap.toMatrix_comp b b b]
    simp only [LinearMap.toMatrix_apply]
    exact p
  have y := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) t s
  change LinearMap.det (J t).toLinearMap = 1
  rw [← LinearMap.det_toMatrix b,y]
  have e : J s = ContinuousLinearMap.id ℝ E := by
    have u : d.run s s = id := funext (d.start s)
    simp [J,u]
  rw [e]
  change (LinearMap.toMatrix b b (LinearMap.id : E →ₗ[ℝ] E)).det = 1
  simp

variable [MeasurableSpace E] [BorelSpace E]

/-- Liouville's theorem without any time derivative of the field. -/
theorem preserves (μ : Measure E) [μ.IsAddHaarMeasure] (s t : ℝ) :
    MeasurePreserving (d.run s t) μ μ := by
  have m := (d.differentiable s t).continuous.measurable
  have inv : Function.LeftInverse (d.run t s) (d.run s t) := fun x => by simp
  have sur : Function.Surjective (d.run s t) := fun x => ⟨d.run t s x,by simp⟩
  refine ⟨m,?_⟩
  ext S hS
  rw [Measure.map_apply m hS]
  have a := lintegral_abs_det_fderiv_eq_addHaar_image μ (m hS)
    (fun x _ => (d.differentiable s t x).hasFDerivAt.hasFDerivWithinAt) inv.injective.injOn
  simpa [d.jac,image_preimage_eq S sur] using a


variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Physical densities pull back by the inverse flow. -/
def transport (s t : ℝ) : Lp ℝ 1 μ →ₗᵢ[ℝ] Lp ℝ 1 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (d.preserves μ t s)

theorem transport_ae (s t : ℝ) (g : Lp ℝ 1 μ) :
    ⇑(d.transport μ s t g) =ᵐ[μ] g ∘ d.run t s :=
  Lp.coeFn_compMeasurePreserving g (d.preserves μ t s)

@[simp] theorem transport_self (s : ℝ) (g : Lp ℝ 1 μ) : d.transport μ s s g = g := by
  apply Lp.ext
  exact (d.transport_ae μ s s g).trans (Filter.Eventually.of_forall fun _ => by simp)

@[simp] theorem transport_trans (r s t : ℝ) (g : Lp ℝ 1 μ) :
    d.transport μ s t (d.transport μ r s g) = d.transport μ r t g := by
  apply Lp.ext
  filter_upwards [d.transport_ae μ s t (d.transport μ r s g),d.transport_ae μ r t g,
    (d.preserves μ t s).quasiMeasurePreserving.ae (d.transport_ae μ r s g)]
    with x a b c
  simp only [a,b,Function.comp_apply,c,compose]

theorem transport_causal (d' : Driver E) {s t : ℝ} (h : EqOn d.v d'.v (uIcc s t)) :
    d.transport μ s t = d'.transport μ s t := by
  have u : d.run t s = d'.run t s := funext (d.causal d' (by rwa [uIcc_comm]))
  unfold transport
  congr 1
