/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftTransport

/-! # Propagation of zero magnetic divergence across the moving transition layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {c x : Space} {t T τ : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}

variable {I : Set ℝ}

theorem slide_zero {V : Set Space} (o : IsOpen Ω) (s : Side Ω B) (v : IsOpen V)
    (j : ∀ y ∈ V, u t y = slide c B t y ∧ y - t • c ∈ Ω) (hx : x ∈ V) :
    ∀ᶠ y in 𝓝 x, fieldDiv (MHD.G u t) y = 0 := by
  have m : EqOn (MHD.G u t) (fun y => B (y - t • c)) V := by
    intro y hy
    rw [MHD.G,(j _ hy).1]
    rfl
  filter_upwards [v.mem_nhds hx] with y hy
  have e := (j y hy).2
  rw [fieldDiv,(m.eventuallyEq_of_mem (v.mem_nhds hy)).fderiv_eq,
    shifted_D (MHD.side_analytic o s e).contDiffAt]
  exact s.div _ e

theorem Edges.off_middle (a : Edges φ c Ω B u I) (h : ContDiff ℝ ∞ φ)
    (o : IsOpen Ω) (s : Side Ω B) (ht : t ∈ I) (hx : x ∈ band φ (1/8) (7/8))
    (n : φ x ∉ Icc (1/4) (3/4)) : ∀ᶠ y in 𝓝 x, fieldDiv (MHD.G u t) y = 0 := by
  by_cases l : φ x < 1/4
  · exact slide_zero o s (band_open h _ _) (a.low _ ht) ⟨hx.1,l⟩
  have j : 3/4 < φ x := lt_of_not_ge (fun d => n ⟨le_of_not_gt l,d⟩)
  exact slide_zero o s (band_open h _ _) (a.high _ ht) ⟨j,hx.2⟩

/-- The transport velocity may be cut off near both edges, since
magnetic divergence there already vanishes by exact comparison.
The auxiliary flow therefore never exits the band. -/
theorem Edges.solenoidal (a : Edges φ c Ω B u I)
    (h : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ) (o : IsOpen Ω) (s : Side Ω B)
    (co : Convex ℝ I) (k : IsCompact I) (h₀ : 0 ∈ I)
    (r : ∀ t ∈ I, ∀ x ∈ band φ (1/8) (7/8), ContDiffAt ℝ 2 (Function.uncurry u) (t,x))
    (law : ∀ t ∈ I, ∀ x ∈ band φ (1/8) (7/8), Interior.advect (MHD.U u) (MHD.G u) t x =
      fderiv ℝ (MHD.U u t) x (MHD.G u t x) - fieldDiv (MHD.U u t) x • MHD.G u t x)
    (zero : ∀ x ∈ band φ (1/8) (7/8), fieldDiv (MHD.G u 0) x = 0)
    (ht : t ∈ I) (hx : x ∈ band φ (1/8) (7/8)) : fieldDiv (MHD.G u t) x = 0 := by
  let W := band φ (1/8) (7/8)
  have w : IsOpen W := band_open h _ _
  have m : {x | φ x ∈ Icc (1/4) (3/4)} ⊆ W :=
    fun _ b => ⟨lt_of_lt_of_le (by norm_num) b.1,lt_of_le_of_lt b.2 (by norm_num)⟩
  obtain ⟨η,e,l,g,j⟩ := cutoff_exists (band_compact h ks (by norm_num) _) w m
  let X : ℝ → Space → Space := fun q y => η y • MHD.U u q y
  have vel : LocalVelocity W (tsupport η) I X := by
    refine ⟨w,l.isCompact,g,?_,?_⟩
    · intro q hq y hy
      have c : ContDiff ℝ 2 (fun z : ℝ × Space => η z.2) :=
        (e.of_le (by simp)).comp contDiff_snd
      exact c.contDiffAt.smul (MHD.smooth_U (r q hq y (g hy)))
    intro q _ y _ hy
    rw [show X q y = η y • _ from rfl,image_eq_zero_of_notMem_tsupport hy,zero_smul]
  obtain ⟨S,P,b,f⟩ := vel.flow k
  refine Solenoidal.auxiliary_propagate
    (fun q hq y hy => MHD.smooth_G (r q hq y hy)) ?_ b f co h₀ zero ht hx
  intro q hq y hy
  refine Solenoidal.replace_velocity w hy (U := MHD.U u)
    (fun z hz => MHD.smooth_U (r _ hq _ hz)) (fun z hz => MHD.smooth_G (r _ hq _ hz))
    (law _ hq) ?_
  by_cases d : φ y ∈ Icc (1/4) (3/4)
  · left
    filter_upwards [j y d] with z hz
    change η z • MHD.U u q z = MHD.U u q z
    rw [show η z = 1 from hz,one_smul]
  exact Or.inr (a.off_middle h o s hq hy d)

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
