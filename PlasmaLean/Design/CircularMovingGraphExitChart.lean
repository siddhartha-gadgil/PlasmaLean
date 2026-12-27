/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallJacExit

/-! # Measurable first-exit coordinates on one wall fundamental domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Set MeasureTheory Fields Filter
open scoped RealInnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q : ℝ}

/-- A single fundamental domain covers the boundary exactly once. -/
structure ExitChart (U : Set Space) (K : ℝ × ℝ → Space) (A : Set (ℝ × ℝ)) : Prop where
  op : IsOpen U
  dk : Differentiable ℝ K
  measurable : MeasurableSet A
  bij : BijOn K A (frontier U)

variable {K : ℝ × ℝ → Space} {U : Set Space} {A : Set (ℝ × ℝ)}

namespace ModalFlow
variable (F : ModalFlow B ψ m q) (z : V)

/-- Launches inside the vessel lost by time h, including terminal contacts. -/
def lost (U : Set Space) (h : ℝ) : Set PhasePoint :=
  {x | x.1 ∈ U ∧ ∃ t ∈ Icc 0 h, (F.run z t x).1 ∉ U}

/-- Surface parameters followed by time in the position slot, with physical
velocity in the velocity slot. -/
def exitPiece (U : Set Space) (K : ℝ × ℝ → Space) (A : Set (ℝ × ℝ)) (h : ℝ) :
    Set PhasePoint :=
  {p | (p.1 0,p.1 1) ∈ A ∧ p.1 2 ∈ Ioc 0 h ∧
    ∀ t ∈ Ico 0 (p.1 2), (F.run z t (F.fromWall z K p)).1 ∈ U}

theorem exit_first (w : ExitChart U K A) (h : ℝ) :
    F.FirstPiece z K U (F.exitPiece z U K A h) where
  chart _ a _ b e := w.bij.injOn a.1 b.1 e
  pos _ a := a.2.1.1.le
  wall _ a := by
    have e := w.bij.mapsTo a.1
    rw [w.op.frontier_eq] at e
    exact e.2
  inside _ a := a.2.2

theorem exit_measurable (w : ExitChart U K A) (h : ℝ) :
    MeasurableSet (F.exitPiece z U K A h) := by
  let P (p : PhasePoint) (t : ℝ) := (F.run z t (F.fromWall z K p)).1
  have cp : Continuous (Function.uncurry P) :=
    ((F.smooth z).continuous.comp (continuous_snd.prodMk
      ((F.fromWall_diff z w.dk).continuous.comp continuous_fst))).fst
  have e : F.exitPiece z U K A h =
      {p : PhasePoint | (p.1 0,p.1 1) ∈ A} ∩ {p : PhasePoint | p.1 2 ∈ Ioc 0 h} ∩
        ⋂ r : ℚ, ({p : PhasePoint | p.1 2 ≤ (r:ℝ)} ∪
          {p | ∀ t ∈ Icc 0 (r:ℝ), P p t ∈ U}) := by
    ext p
    simp only [exitPiece,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_union]
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨⟨a,b⟩,fun r => or_iff_not_imp_left.mpr fun l t ht => ?_⟩
      exact c t ⟨ht.1,ht.2.trans_lt (lt_of_not_ge l)⟩
    rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a,b,fun t ht => ?_⟩
    obtain ⟨r,lo,hi⟩ := exists_rat_btwn ht.2
    exact (c r).resolve_left hi.not_ge t ⟨ht.1,lo.le⟩
  rw [e]
  refine ((w.measurable.preimage (show Measurable (fun p : PhasePoint => (p.1 0,p.1 1))
    by fun_prop)).inter (measurableSet_Ioc.preimage (by fun_prop))).inter ?_
  refine MeasurableSet.iInter fun r => MeasurableSet.union ?_
    (survival_open (p := P) (h := (r:ℝ)) w.op cp.continuousOn).measurableSet
  exact measurableSet_le (by fun_prop) measurable_const

private theorem first_contact {p : ℝ → Space} {h : ℝ} (op : IsOpen U)
    (cp : Continuous p) (start : p 0 ∈ U) (lost : ∃ t ∈ Icc 0 h, p t ∉ U) :
    ∃ t ∈ Ioc 0 h, p t ∈ frontier U ∧ ∀ r ∈ Ico 0 t, p r ∈ U := by
  let S := Icc 0 h ∩ p ⁻¹' Uᶜ
  have compact : IsCompact S := isCompact_Icc.inter_right (op.isClosed_compl.preimage cp)
  obtain ⟨t,⟨ht,out⟩,min⟩ := compact.exists_isMinOn lost continuous_id.continuousOn
  have pos : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact out start)
  have inside (r : ℝ) (hr : r ∈ Ico 0 t) : p r ∈ U :=
    by_contra fun bad => hr.2.not_ge (min (show r ∈ S from ⟨⟨hr.1,hr.2.le.trans ht.2⟩,bad⟩))
  refine ⟨t,⟨pos,ht.2⟩,?_,inside⟩
  rw [op.frontier_eq]
  refine ⟨?_,out⟩
  have a : ∀ᶠ r in 𝓝[<] t, p r ∈ U := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds pos)] with r hr lo
    exact inside _ ⟨lo.le,hr⟩
  exact mem_closure_of_tendsto cp.continuousAt.continuousWithinAt a

/-- Every lost launch has an exact first contact, without a null-set exception. -/
theorem exit_image (w : ExitChart U K A) (h : ℝ) :
    F.fromWall z K '' F.exitPiece z U K A h = F.lost z U h := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    have start := hp.2.2 0 ⟨le_rfl,hp.2.1.1⟩
    rw [F.start] at start
    refine ⟨start,p.1 2,⟨hp.2.1.1.le,hp.2.1.2⟩,?_⟩
    have hit : F.run z (p.1 2) (F.fromWall z K p) = (K (p.1 0,p.1 1),p.2) := by
      simpa [fromWall] using F.inverse z (-(p.1 2)) (K (p.1 0,p.1 1),p.2)
    rw [hit]
    exact (F.exit_first z w h).wall p hp
  rintro ⟨start,hit⟩
  have cp : Continuous (fun t => (F.run z t x).1) :=
    ((F.smooth z).continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).fst
  obtain ⟨t,ht,fr,inside⟩ := first_contact w.op cp (by simpa [F.start]) hit
  obtain ⟨y,hy,eq⟩ := w.bij.surjOn fr
  let p : PhasePoint := (WithLp.toLp 2 ![y.1,y.2,t],(F.run z t x).2)
  have back : F.fromWall z K p = x := by
    change F.run z (-t) (K y,(F.run z t x).2) = x
    rw [eq]
    exact F.inverse z t x
  exact ⟨p,⟨hy,ht,by rw [back]; exact inside⟩,back⟩

end ModalFlow
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
