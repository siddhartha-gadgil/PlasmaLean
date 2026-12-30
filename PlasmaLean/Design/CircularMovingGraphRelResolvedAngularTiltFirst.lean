/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRadius

/-! # Cancellation at zero shift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open RelJump

open Tail

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {A L C U V₀ H S J t X Y ξ : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {g : Kernel} {η θ : ℝ → ℝ}

theorem first_bound {k z s c n h S D : ℝ} (pc : |c| ≤ D) (pn : |n| ≤ D)
    (r : |z-h| ≤ D) (ds : |s| ≤ S) :
    |k*(c+n) + s*k*z - s*k*h| ≤ |k| * ((3+|S|)*D) := by
  have p := (abs_nonneg _).trans pc
  rw [show k*(c+n) + s*k*z - s*k*h = k*(c+n+s*(z-h)) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  linarith only [p,(abs_add_le ..).trans (add_le_add pc pn),
    mul_le_mul (ds.trans (le_abs_self _)) r (abs_nonneg _) (abs_nonneg _)]

theorem Control.first (a : Control m b rate A L S U V₀ δ g d η θ)
    (pm : ∀ i, 0 < m i) (e : Smooth b) (cc : ∀ i, Continuous (c i))
    (v : 0 ≤ V₀) (x : Radius m b c A X) (y : Radius m b c L Y)
    (ck : Continuous K) (t : ℝ) :
    Controlled m rate δ L S t K b c (fun w => rayTest K t w (flux m g 0 w))
      (initialCap A X Y V₀ d) := by
  have u (i) (w : Ray) (p : Space) (l : ‖p‖ ≤ L) :
      let Z := initialCap A X Y V₀ d p
      |c i p| ≤ Z ∧ |normal m b i w p| ≤ Z ∧ ‖fderiv ℝ (normal m b i w) p‖ ≤ Z ∧
        |kappa (tangent m b i p) w| ≤ Z := by
    dsimp only [initialCap]
    split
    · rename_i h
      obtain ⟨q,r,s,t⟩ := x.start i w p h
      have j : X ≤ d p + X := le_add_of_nonneg_left (a.nonnegJ p)
      exact ⟨q.trans j,r.trans j,s.trans j,t.trans j⟩
    obtain ⟨q,r,s,t⟩ := y.start i w p l
    have j : Y ≤ V₀+Y := le_add_of_nonneg_left v
    exact ⟨q.trans j,r.trans j,s.trans j,t.trans j⟩
  refine ⟨e,cc,flux_family pm a.smooth ck t 0,fun i w p _ hp => (u i w p hp).2,?_⟩
  intro i w p np hp s ds z
  have j : |launchError m b rate δ g i w p| ≤ initialCap A X Y V₀ d p := by
    refine (a.start i w p np hp).trans ?_
    unfold initialCap
    split
    · exact le_add_of_nonneg_right (zero_le_one.trans x.one)
    exact le_add_of_nonneg_right (zero_le_one.trans y.one)
  exact first_bound (u i w p hp).1 (u i w p hp).2.1 j ds


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
