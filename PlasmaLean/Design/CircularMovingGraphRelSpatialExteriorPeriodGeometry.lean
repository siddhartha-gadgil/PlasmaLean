/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPeriod
public import PlasmaLean.Design.CircularMovingGraphRelSpatialQuiet
public import PlasmaLean.Design.CircularMovingGraphCurrentExterior
public import PlasmaLean.Design.CircularWallTubeUnique
public import PlasmaLean.Design.CircularWallExtendGraph

/-! # A collar of exterior meridians inside the fixed conducting wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
namespace ExteriorPeriod

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}

/-- Transport the outward reference normal collar by the same map as the plasma. -/
def roll (o : CurvedFace) (Ψ : Space ≃ₜ Space) (p : ℝ × AnglePoint) : Space :=
  Ψ (o.tube p)

def offset (o : CurvedFace) (Ψ : Space ≃ₜ Space) (r : ℝ) (q : AnglePoint) : Space :=
  roll o Ψ (r,q)

theorem smooth (g : RegularMove Ψ) (o : CurvedFace) : ContDiff ℝ 2 (roll o Ψ) :=
  (g.smooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ 15)).comp
    (o.tube_analytic o.normal_analytic).contDiff

theorem periodic (o : CurvedFace) (Ψ : Space ≃ₜ Space) : Angles (roll o Ψ) :=
  ⟨fun r a b => congrArg Ψ (o.tube_angles.1 r a b),
   fun r a b => congrArg Ψ (o.tube_angles.2 r a b)⟩

/-- In particular the original poloidal parametrizations are carried to
the new ones by an ambient homeomorphism supported inside the vessel. -/
def Encloses (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space)
    (J : AnglePoint → Space) : Prop :=
  ∃ Φ : Space ≃ₜ Space, EqOn Φ id Wᶜ ∧
    (∀ q, Φ (torusMap v.S v.w q) = J q) ∧
    closure (core v.S v.w) ⊆ Φ '' core v.S v.w ∧
    Φ '' closure (core v.S v.w) ⊆ W

/-- A fixed, embedded annulus of enclosing tori. The chart at zero
specifies the homotopy class, with positive offsets off the plasma. -/
structure Strip (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space)
    (o : CurvedFace) (Ψ : Space ≃ₜ Space) (δ : ℝ) : Prop where
  pos : 0 < δ
  anchor : offset o Ψ 0 = torusMap v.S v.w
  exterior : ∀ r ∈ Ioc 0 δ, ∀ q, offset o Ψ r q ∈ W \ closure (core v.S v.w)
  encloses : ∀ r ∈ Ioc 0 δ, Encloses v W (offset o Ψ r)
  separated : ∀ r ∈ Icc 0 δ, ∀ s ∈ Icc 0 δ, ∀ q p,
    offset o Ψ r q = offset o Ψ s p → r = s ∧ o.toTestFace.map q = o.toTestFace.map p

private theorem contains (oo : o.Outward (core o.R o.z))
    (ax : Axis.circle 0 ∈ core o.R o.z) (F : Space ≃ₜ Space)
    (fix : F (Axis.circle 0) = Axis.circle 0)
    (away : ∀ q, F (o.toTestFace.map q) ∉ closure (core o.R o.z)) :
    closure (core o.R o.z) ⊆ F '' core o.R o.z := by
  let A := core o.R o.z
  let B := F '' A
  have op : IsOpen A :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have con : IsPreconnected (closure A) :=
    (isPathConnected_pathComponentIn (pathComponentIn_subset ax)).isConnected.isPreconnected.closure
  have cover : closure A ⊆ B ∪ (closure B)ᶜ := by
    intro z hz
    by_cases h : z ∈ closure B
    · unfold B A at h
      rw [← F.image_closure,o.closure_core_eq oo,image_union] at h
      rcases h with h|⟨_,⟨q,rfl⟩,rfl⟩
      · exact Or.inl h
      exact False.elim (away q hz)
    exact Or.inr h
  intro z hz
  by_contra h
  have neg : z ∈ (closure B)ᶜ := (cover hz).resolve_left h
  obtain ⟨_,_,hb,hn⟩ := con B (closure B)ᶜ (F.isOpenMap _ op) isClosed_closure.isOpen_compl
    cover ⟨_,subset_closure ax,_,ax,fix⟩ ⟨_,hz,neg⟩
  exact hn (subset_closure hb)

variable (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
include w

theorem strip_exists : ∃ δ, Strip v W o Ψ δ := by
  have ax : Axis.circle 0 ∈ core o.R o.z := w.ref.nest (subset_closure w.axis)
  have gap : range o.toTestFace.map ⊆ W := by
    apply Subset.trans _ w.wall.gap
    rw [o.closure_core_eq w.ref.oo]
    exact subset_union_right
  have sub : range o.toTestFace.map ⊆ W \ {Axis.circle 0} := by
    intro z hz
    exact ⟨gap hz,fun e => (disjoint_left.mp o.core_off (show z ∈ core o.R o.z by
      rw [show z = _ from e]; exact ax)) hz⟩
  obtain ⟨a,pa,out⟩ := w.ref.oo
  obtain ⟨b,pb,ext⟩ := o.extend_graph (w.wall.op.sdiff isClosed_singleton) sub
  obtain ⟨c,pc,sep⟩ := o.tube_separated
  obtain ⟨d,pd,ins⟩ := o.small_strip w.wall.op gap
  let δ := min (min a b) (min c d) / 2
  have pδ : 0 < δ := half_pos (lt_min (lt_min pa pb) (lt_min pc pd))
  have bounds (r : ℝ) (hr : r ∈ Icc 0 δ) :
      (|r| < a ∧ |r| < b) ∧ |r| < c ∧ |r| < d := by
    rw [abs_of_nonneg hr.1]
    simpa only [lt_min_iff] using
      hr.2.trans_lt (half_lt_self (lt_min (lt_min pa pb) (lt_min pc pd)))
  have oa (r : ℝ) (hr : r ∈ Ioc 0 δ) (q : AnglePoint) :
      o.tube (r,q) ∉ closure (core o.R o.z) :=
    (out _ ⟨hr.1,(le_abs_self r).trans_lt (bounds r (Ioc_subset_Icc_self hr)).1.1⟩ q).2
  refine ⟨δ,pδ,?_,?_,?_,?_⟩
  · rw [← w.last]
    ext q : 1
    simp [offset,roll,CurvedFace.tube,CurvedFace.ray,movedPoint]
  · intro r hr q
    have hw := ins r (bounds r (Ioc_subset_Icc_self hr)).2.2.le q
    constructor
    · rw [← w.keep]
      exact ⟨_,hw,rfl⟩
    rw [← w.outer,← Ψ.image_closure]
    rintro ⟨z,hz,eq⟩
    exact oa r hr q ((Ψ.injective eq) ▸ hz)
  · intro r hr
    obtain ⟨F,face,fix,_⟩ := ext (fun _ => r) continuous_const (fun _ _ _ => rfl)
      (fun _ => (bounds r (Ioc_subset_Icc_self hr)).1.2)
    have fixed : F (Axis.circle 0) = Axis.circle 0 := fix _ (fun h => h.2 rfl)
    have cover := contains w.ref.oo ax F fixed (fun q => by rw [face]; exact oa r hr q)
    let Φ := Ψ.symm.trans (F.trans Ψ)
    have carry (z : Space) : Φ (Ψ z) = Ψ (F z) := by simp [Φ]
    have onto (A : Set Space) : Φ '' (Ψ '' A) = Ψ '' (F '' A) := by
      rw [image_image,image_image]
      exact congrArg (fun f : Space → Space => f '' A) (funext carry)
    have keep : EqOn Φ id Wᶜ := by
      intro z hz
      have e : Ψ z = z := w.fix hz
      calc
        Φ z = Φ (Ψ z) := congrArg Φ e.symm
        _ = Ψ (F z) := carry z
        _ = z := by rw [fix z (fun h => hz h.1),e]
    refine ⟨Φ,keep,?_,?_,?_⟩
    · intro q
      rw [← w.last,movedPoint,carry,face]
      rfl
    · rw [← w.outer,← Ψ.image_closure,onto]
      exact image_mono cover
    rintro _ ⟨z,hz,rfl⟩
    by_contra h
    have hh : Φ (Φ z) = Φ z := keep h
    exact h ((Φ.injective hh).symm ▸ w.gap hz)
  intro r hr s hs q p eq
  exact sep r s (bounds _ hr).2.1 (bounds _ hs).2.1 q p (Ψ.injective eq)

omit w

/-- A compact sub-band with a strict positive lower offset. -/
def band (o : CurvedFace) (Ψ : Space ≃ₜ Space) (δ : ℝ) :=
  roll o Ψ '' (Icc (δ/2) δ ×ˢ angularCell)

theorem band_compact (g : RegularMove Ψ) (o : CurvedFace) (δ : ℝ) :
    IsCompact (band o Ψ δ) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (smooth g o).continuous

theorem mem_band (o : CurvedFace) (Ψ : Space ≃ₜ Space) {r : ℝ}
    (hr : r ∈ Icc (δ/2) δ) (q : AnglePoint) : offset o Ψ r q ∈ band o Ψ δ := by
  obtain ⟨p,hp,eq⟩ := o.tube_cell r q
  exact ⟨(r,p),⟨hr,hp⟩,congrArg Ψ eq⟩

theorem Strip.band_exterior (h : Strip v W o Ψ δ) :
    band o Ψ δ ⊆ W \ closure (core v.S v.w) := by
  rintro _ ⟨⟨r,q⟩,⟨hr,_⟩,rfl⟩
  exact h.exterior _ ⟨(half_pos h.pos).trans_le hr.1,hr.2⟩ q

end ExteriorPeriod
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
