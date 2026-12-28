/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRealize
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRun
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubePrefix
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLaunchGeometry
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Planar reference at any stopped sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
namespace SheetRun
variable {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C : ℝ} {S : ℝ} {a₀ : Space} {R' T' : ℝ} {I O : Set Space} {y₀ : Space}

open Pulse.Discrepancy.Comparison Column.Change

variable {w : Space} {c₀ : Coordinates}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)}
    {p₁' : Inventory x} {p₂' : Inventory y}

/-- A reference spectrum and orientation for the observation interval.
The source calibrations, charge and collision data are those of the run. -/
structure Ready
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))
    (y₀ w : Space) (I O : Set Space) (c₀ : Coordinates)
    (u : Realization τ e M P' D Z L a.p P rate B l₀ r₀) : Prop where
  origin : c₀.origin = -w
  agree : Agreement c₀ x y l₀ r₀ Z I O
  magnetic : ∀ z, B (c₀.axial z) = c₀.O (step v H y₀ I O z + H y₀)
  clear : ∀ a₀ R' T' E m, Data r c₀ u I O y₀ a₀ R' T' E m → Vanishes c₀ u a₀ R' T' E m

open scoped Classical

def PressureStep (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (l₀ r₀ : Seed (charges e)) :=
  (l₀ = plasmaSeed x e ∧ r₀ = plasmaSeed y e) ∨
  (l₀ = plasmaSeed y e ∧ r₀ = vacuumSeed (charges e))

theorem pattern_seeds
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) (bd : TraceBound v H i o Ψ D)
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))
    (s₀ : Settings s P M P' L c) (cx : p₁'.Cover M P') (cy : p₂'.Cover M P')
    (hm : 0 < M) (hp : max 215000 Transfer.Sensors.reach ≤ P') (pz : 0 ≤ Z)
    (pt : 0 < τ) (length : τ ≤ 10) (large : referenceCap e M P' D 10 P ≤ L)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ s > 0, 0 ≤ rate i s)
    (sg : Pulse.Sample.Singular L rate)
    (pat : Pattern i o Ψ y₀ w I O) :
    ((I = univ ∨ I = ∅) ∧ (O = univ ∨ O = ∅)) ∨
    ∃ (c₀ : Coordinates) (B : ℝ → Space) (l₀ r₀ : Seed (charges e))
      (u : Realization τ e M P' D Z L a.p P rate B l₀ r₀), Ready r y₀ w I O c₀ u ∧ PressureStep x y l₀ r₀ := by
  have cap := (cap_le pt length bd.positive).trans large
  rcases pat with ⟨q,rfl,rfl,rfl⟩|⟨q,rfl,rfl,rfl⟩|flat
  · obtain ⟨_,t₁,t₂,_⟩ := tangential wall q
    obtain ⟨c₀,B,o₀,_,align,field,me,limit,tan⟩ :=
      setup (w:=w) (wall.reg.normal_unit i q) t₁ t₂ (bd.core q) (bd.inside q)
    obtain ⟨u⟩ := Column.realize a.p P pt hm s₀.bp hp (Inventory.Cover.fits p₁' cx e)
      (Inventory.Cover.fits p₂' cy e) pz me limit tan
      (Hm:=c₀.O (v.F (movedPoint Ψ i q))) (Hp:=c₀.O (v.G (movedPoint Ψ i q)))
      (by intro z; rw [field]; split <;> rfl) h ct pr cap sg
    refine Or.inr ⟨c₀,B,_,_,u,⟨o₀,inner_agreement align,?_,fun _ _ _ _ _ d =>
      d.inner_sheet wall align field length s₀ cx cy⟩,.inl ⟨rfl,rfl⟩⟩
    intro z
    have sign : z ∈ insidePlane (movedNormal Ψ i q) w ↔ c₀.axial z < 0 := by
      simp [insidePlane,align]
    by_cases l : c₀.axial z < 0 <;> simp [step,field,sign,l]
  · obtain ⟨_,_,_,t₁,t₂⟩ := tangential wall q
    obtain ⟨c₀,B,o₀,_,align,field,me,limit,tan⟩ :=
      setup (w:=w) (wall.reg.normal_unit o q) t₁ t₂ (bd.outside q) (bd.vacuum q)
    obtain ⟨u⟩ := Column.realize a.p P pt hm s₀.bp hp (Inventory.Cover.fits p₂' cy e)
      (fits_vacuum (charges e) hm.le P') pz me limit tan
      (Hm:=c₀.O (v.G (movedPoint Ψ o q))) (Hp:=c₀.O ((H+v.correction.Y) (movedPoint Ψ o q)))
      (by intro z; rw [field]; split <;> rfl) h ct pr cap sg
    refine Or.inr ⟨c₀,B,_,_,u,⟨o₀,outer_agreement align,?_,fun _ _ _ _ _ d =>
      d.outer_sheet wall align field length s₀ cy⟩,.inr ⟨rfl,rfl⟩⟩
    intro z
    have sign : z ∈ insidePlane (movedNormal Ψ o q) w ↔ c₀.axial z < 0 := by
      simp [insidePlane,align]
    by_cases l : c₀.axial z < 0 <;> simp [step,field,sign,l,add_comm]
  exact Or.inl flat

theorem pattern_reference
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) (bd : TraceBound v H i o Ψ D)
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))
    (s₀ : Settings s P M P' L c) (cx : p₁'.Cover M P') (cy : p₂'.Cover M P')
    (hm : 0 < M) (hp : max 215000 Transfer.Sensors.reach ≤ P') (pz : 0 ≤ Z)
    (pt : 0 < τ) (length : τ ≤ 10) (large : referenceCap e M P' D 10 P ≤ L)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ s > 0, 0 ≤ rate i s)
    (sg : Pulse.Sample.Singular L rate)
    (pat : Pattern i o Ψ y₀ w I O) :
    ((I = univ ∨ I = ∅) ∧ (O = univ ∨ O = ∅)) ∨
    ∃ (c₀ : Coordinates) (B : ℝ → Space) (l₀ r₀ : Seed (charges e))
      (u : Realization τ e M P' D Z L a.p P rate B l₀ r₀), Ready r y₀ w I O c₀ u := by
  rcases pattern_seeds wall bd r s₀ cx cy hm hp pz pt length large ct pr sg pat with
    f | ⟨c₀,B,l₀,r₀,u,ref,_⟩
  · exact Or.inl f
  exact Or.inr ⟨c₀,B,l₀,r₀,u,ref⟩

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
