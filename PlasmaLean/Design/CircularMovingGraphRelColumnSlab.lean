/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDrive
public import PlasmaLean.Design.CircularMovingGraphRelColumnSymmetry

/-! # Removal of the transverse projection on a prescribed spacetime cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open MaxwellGroup.Kernel

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R δ W h b : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {p : 0 ≤ T} {k : MaxwellGroup.Kernel} {n : Space} {D : Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

/-- Planar data are needed only on a finite extension of the observation
region. The initial profiles can jump across planes normal to n. -/
structure Slab (n : Space) (T b W : ℝ) (x₀ : Total) (u₀ : MaxwellGroup.State)
    (D : Field) : Prop where
  unit : ‖n‖ = 1
  radius : 0 ≤ b
  large : b + T + 5 + 2*(b+1) ≤ W
  incident : ∀ y : Space, ⟪y,n⟫ = 0 → ∀ t x, D.val t (x+y) = D.val t x
  field : ∀ y : Space, ⟪y,n⟫ = 0 → ‖y‖ ≤ 2*(b+1) → Invariant y (b+T+3+1) u₀
  phase : ∀ y : Space, ⟪y,n⟫ = 0 → ‖y‖ ≤ 2*(b+1) →
    ∀ᵐ z ∂ν, z.1 ∈ closedBall 0 (b+T+3) → x₀ (z.1+y,z.2) = x₀ z

variable (sl : Slab n T b W x₀ u₀ D) (unit : k.UnitAt h) (small : h ≤ 1) (pd : 0 < δ)
    (r : Model m q pm k p D n W (ρ+δ⁻¹) M N P R (a.gain hr δ) x₀ u₀ u f)

include sl unit small pd r

theorem Slab.transverse (y : Space) (e : ⟪y,n⟫ = 0) (l : ‖y‖ ≤ 2*(b+1))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ᵐ z ∂ν, z.1 ∈ closedBall 0 (b+3) → f t (z.1+y,z.2) = f t z) ∧
    ∀ᵐ x, x ∈ closedBall 0 (b+3) →
      current m q pm (f t) (x+y) = current m q pm (f t) x := by
  have d : b+T+3+2+‖y‖ ≤ W := by linarith [sl.large]
  have h₀ {s : ℝ} (hs : s ∈ Icc 0 T)
      {x : Space} (hx : x ∈ closedBall (0:Space) (b+T+3-s)) :=
    r.fields unit small e d (sl.field y e l) (sl.incident y e) hs hx
  obtain ⟨w,z⟩ := symmetry a hr pd pm (E k p u) (B k p D u) y (b+T+3)
    (fun _ hs _ hx => (h₀ hs hx).1) (fun _ hs _ hx => (h₀ hs hx).2)
    (sl.phase y e l) r.equation ht
  have c : b+3 ≤ b+T+3-t := by linarith [ht.2]
  exact ⟨w.mono fun _ j v => j (closedBall_subset_closedBall c v),
    z.mono fun _ j v => j (closedBall_subset_closedBall c v)⟩

theorem Slab.flat {t : ℝ} (ht : t ∈ Icc 0 T) : Flat n (b+1) (current m q pm (f t)) := by
  intro y e l
  rw [show b+1+2 = b+3 by ring]
  exact (sl.transverse unit small pd r y e l ht).2

theorem Slab.local_drive {t : ℝ} (ht : t ∈ Icc 0 T) :
    let J := current m q pm (f t)
    localization 0 b (k.source (project k n W J)) =
    localization 0 b (k.blend (k.blend (k.source J))) :=
  (sl.flat unit small pd r ht).drive_eq sl.unit unit small (by linarith [sl.large,sl.radius])

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
