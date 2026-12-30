/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressClassicalWork
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressClassical

/-! # Characterization of the strong pressure conditions by the weak form -/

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

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable {e : Strain u s} {k : Audit.Labels u s} {x : s.V} {w : Dilation.KineticSpace v}

variable {u s} (a : Spatial u s e k x)

/-- A C¹ field test may be chosen independently on either interface. -/
theorem Spatial.equilibrium (hr : 0 < ρ) (hs : 0 < σ) :
    Audit.Represents s.j x w ↔ a.equations w := by
  have e := balance_iff u s e k hr hs x w
  constructor
  · intro h
    have b := a.bulk_eq hr hs h
    obtain ⟨j,l⟩ := a.jumps
    have fi : ∀ z, a.first z = 0 := by
      apply boundary_zero u.reg j.1 j.2
      intro Y c
      obtain ⟨R,r,p,q⟩ := isolate u c
      have d : WallMotion i o Ψ W (Audit.component Ψ i Y) 0 Y R 0 :=
        ⟨c,r,contDiff_const,by simp,fun _ => rfl,congrFun p,congrFun q,by simp⟩
      have y := (a.work_sum b d).symm.trans ((e.mpr h) d)
      have t : boundary Ψ o a.last 0 = 0 := by simp [boundary]
      rwa [t,add_zero] at y
    refine ⟨b,fi,boundary_zero u.reg l.1 l.2 ?_⟩
    intro Y c
    have d : PlasmaMotion i o Ψ (Audit.component Ψ i Y) (Audit.component Ψ o Y) Y Y :=
      ⟨c,c,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    obtain ⟨T,t⟩ := d.launch u.ref.oo u.wall.op (by rw [u.outer]; exact u.gap)
    have y := (a.work_sum b t).symm.trans ((e.mpr h) t)
    simpa [boundary,fi] using y
  rintro ⟨b,h,g⟩
  apply e.mp
  intro f z I J T d
  exact (a.work_sum b d).trans (by simp [boundary,h,g])

/-- The mass-space acceleration is a priori only an L² class. Its two
bulk equalities are almost everywhere and each moving pressure equation
is pointwise. No time regularity of the chosen smooth representatives is
needed beyond the stated regularity of the displacement. -/
theorem classical_iff (hr : 0 < ρ) (hs : 0 < σ)
    {f : ℝ → s.V} (h : f 0 = x) (j : deriv (s.j ∘ f) 0 = w)
    (c : Continuous f) (d : ContDiff ℝ 2 (s.j ∘ f))
    (a : ∀ t, Spatial u s e k (f t)) :
    Weak s.j x w f ↔ ∀ t, (a t).equations (-deriv (deriv (s.j ∘ f)) t) :=
  (strong_iff h j c d).trans (forall_congr' fun t => (a t).equilibrium hr hs)

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
