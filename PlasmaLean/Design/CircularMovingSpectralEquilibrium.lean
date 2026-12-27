/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothMultiplier
public import PlasmaLean.Design.CircularMovingSmoothArea

/-! # Equilibrium from spectral pressure estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

open Frequency SmoothBoundary

open TraceProduct

/-- Equilibrium outside fixed winding tubes from moving vacuum data and energy decay. -/
theorem spectral_equilibrium {r : ℕ} (hr : 5 ≤ r) {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {h : V} (hp : 0 < μ) {l p q : ℝ} (pl : 0 < l)
    (t : TraceProduct E₁ ScalarModes) (u : TraceProduct E₂ ScalarModes)
    (a b : ((ScalarModes × ScalarModes) × ℝ) × V → E₁) (d e : ((ScalarModes × ScalarModes) × ℝ) × V → E₂)
    (ca : ContDiffAt ℝ 1 a (0,h)) (cb : ContDiffAt ℝ 1 b (0,h))
    (cd : ContDiffAt ℝ 1 d (0,h)) (ce : ContDiffAt ℝ 1 e (0,h))
    {H : Space → Space} (hh : (h : Jet K n) = jet K n H)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z)))
    {Ω : Set Space} (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ Ω) (vac : VacuumField Ω H)
    (inc : K ⊆ core s.R s.z)
    (o : CurvedFace) {O : Set Space} {T : Map3}
    {ξ β : ℝ} (mark : MarkedSeed T (o.X ∘ T) ξ β) (irr : Irrational ξ)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ran : range o.toTestFace.map = range T)
    (op : IsOpen O) (sub : closure (i.annulus o) ⊆ O)
    (trow : ∀ z y, t.row z y = synthesis r y z)
    (urow : ∀ z y, u.row z y = synthesis r y z)
    (pos : ∀ a u, 0 < i.R a u) {f : Space → ℝ}
    (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (jump₁ : i.BaseJump l μ p q) (jump₂ : o.BaseJump l μ q 0)
    (ref₁ : t.Reference i a b (0,h)) (ref₂ : u.Reference o d e (0,h))
    (shape : ∀ x : ScalarModes × ScalarModes, ShapeDerivative i o (synthesis (r+1) x.1) (synthesis (r+1) x.2))
    (shellReg : ∀ x, ContDiffOn ℝ 2 (shape (x,0)).shell.Y O)
    (motion₁ : ∀ x, t.PressurePath i a b (shapePath h x) (synthesis (r+1) x.1)
      (shape x).innerSide.Y (shape x).shell.Y)
    (motion₂ : ∀ x, u.PressurePath o d e (shapePath h x) (synthesis (r+1) x.2)
      (shape x).shell.Y (shape x).outside.Y)
    (outPos : ∀ a u, 0 < o.R a u) (cover : core o.R o.z ⊆ K)
    (realize : ∀ᶠ w : ((ScalarModes × ScalarModes) × ℝ) × V in 𝓝 (0,h),
      ∀ (U : Set Space) (Y : Space → Space), K ⊆ U → VacuumField U Y →
      (w.2 : Jet K n) = jet K n Y →
      Nonempty (TraceVacuum l (w.2 : Jet K n)
        (fun r => t.field r (a w)) (fun r => t.field r (b w))
        (fun r => u.field r (d w)) (fun r => u.field r (e w))))
    {C : ℝ} (pc : 0 ≤ C)
    (decay : ∀ n j k,
      |l * totalEnergy (shape (pairBuild (r+1) n (Pi.single j 1)))
        (shape (pairBuild (r+1) n (Pi.single k 1)))| *
      R (tag (square n) j) (tag (square n) k) ^ (r+1+4) ≤
      C * min (R (tag (square n) j) 0) (R (tag (square n) k) 0))
    {W : Set (((ScalarModes × ScalarModes) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    i.ProjectedChange t a b (periodPath (ScalarModes × ScalarModes) h) (l⁻¹ • (longitudeField + gradient f)) →
    let change := fun (w : V) (A : Space → Space) =>
      i.FieldChange t a b (incidentPath (ScalarModes × ScalarModes) h w) 0 ∧
      o.FieldChange u d e (incidentPath (ScalarModes × ScalarModes) h w) (l⁻¹ • A)
    (∀ z : Frame K, ∃ g : HarmonicSide (core o.R o.z)ᶜ,
      MemLp g.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      change (dipoleJet incl z) (dipole μ z.centre z.u z.v + g.Y) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r,
        ⟪u.field r (e (incidentPath (ScalarModes × ScalarModes) h (dipoleJet incl z) s)),o.N r⟫ = 0) →
    (∃ φ : Space → ℝ, (∀ r, ContDiffAt ℝ 1 φ (o.toTestFace.map r)) ∧
      change (unitJet incl (link_ok (fun x hx => thin x (subset_closure (inc hx)))))
        (linkField μ 1 + gradient φ))
    → ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (amps : Fin N → ℝ) (x₁ : ScalarModes) (x₂ : ScalarModes) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ (let w := (((x₁,x₂),s),z)
            (∀ r, ‖t.field r (b w)‖^2 - ‖t.field r (a w)‖^2 = 2*(μ*(p-q)/l^2)) ∧
            (∀ r, ‖u.field r (e w)‖^2 - ‖u.field r (d w)‖^2 = 2*(μ*(q-0)/l^2))) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (amps i) p) = amps i) ∧
          BoundedWinding μ (totalCurrent m ρ amps) ∧
          let C := ⋃ i, (m i).tube ρ
          let J := totalCurrent m ρ amps
          let w := (((x₁,x₂),s),z)
          IsCompact C ∧ K ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
          (z : Jet K n) = jet K n (volumeField μ J) ∧
          ∃ v : TraceVacuum l (z : Jet K n)
            (fun r => t.field r (a w)) (fun r => t.field r (b w))
            (fun r => u.field r (d w)) (fun r => u.field r (e w)),
            Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) := by
  have hs : 4 ≤ r := by omega
  have mi := smooth_multiplier hs i.jump_smooth i.jump_periodic
  have mo := smooth_multiplier hs o.jump_smooth o.jump_periodic
  have ai := smooth_multiplier hs i.area_smooth i.area_periodic
  have ao := smooth_multiplier hs o.area_smooth o.area_periodic
  have hv : 4 ≤ r+1 := by omega
  have tv : CoversTests (values hv) := fun g c p =>
    synthesis_inversion hv c.continuous p (realLoad_summable _ c p)
  have ct (y) : Continuous fun z => t.row z y := by
    simp_rw [trow]
    exact synthesis_continuous hs y
  have cu (y) : Continuous fun z => u.row z y := by
    simp_rw [urow]
    exact synthesis_continuous hs y
  have reg₁ := values_regular hv (by omega)
  have reg₂ := reg₁
  have faithful₁ := values_faithful hv
  have faithful₂ := faithful₁
  refine i.derivative_equilibrium incl cl hp pl t u a b d e ca cb cd ce hh
    s out cp radius thin sc vac inc o mark irr oi oo nest ran op sub
    (values hv) (values hv) faithful₁ faithful₂ reg₁ reg₂ ct cu ?_ ?_ tv tv
    (loseOne id) (loseOne id) single_compact single_compact ?_ ?_ ?_ ?_
    pos reg jump₁ jump₂ ref₁ ref₂ shape shellReg motion₁ motion₂ outPos cover realize
    (pairTrials (r+1)) (pairTrials_finite _) (pairTrials_mono _) (pairTrials_dense _) nw ?_
  · intro y
    simp_rw [trow]
    exact synthesis_periodic y
  · intro y
    simp_rw [urow]
    exact synthesis_periodic y
  · intro x
    simp_rw [trow]
    exact synthesis_loseOne r x
  · intro x
    simp_rw [urow]
    exact synthesis_loseOne r x
  · simp_rw [trow]
    exact mi
  · simp_rw [urow]
    exact mo
  intro M shift
  let F := fun w => (t.residual (μ*(p-q)/l^2) a b w,u.residual (μ*(q-0)/l^2) d e w)
  let L := shapePart F h
  let B := pairingProduct i o (values hv) (values hv) t.row u.row
    (fun x => (reg₁ x).1.continuous) (fun x => (reg₂ x).1.continuous) ct cu l
  have hf : ContDiffAt ℝ 1 F (0,h) :=
    (t.smooth _ ca cb).prodMk (u.smooth _ cd ce)
  let r₁ := fun y : ScalarModes × ScalarModes => fun z => t.row z y.1
  let s₂ := fun y : ScalarModes => fun z => u.row z y
  have rows (x) : r₁ (L x) = shapeRow i ((values hv) x.1) (shape x).innerSide.Y (shape x).shell.Y ∧
      s₂ (L x).2 = shapeRow o ((values hv) x.2) (shape x).shell.Y (shape x).outside.Y := by
    constructor
    · funext z
      exact (TraceProduct.direction F h hf x ((t.row z).comp (ContinuousLinearMap.fst ℝ ScalarModes ScalarModes))).unique
        (t.row_variation i a b (μ*(p-q)/l^2) (motion₁ x) z)
    · funext z
      exact (TraceProduct.direction F h hf x ((u.row z).comp (ContinuousLinearMap.snd ℝ ScalarModes ScalarModes))).unique
        (u.row_variation o d e (μ*(q-0)/l^2) (motion₂ x) z)
  have ck : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have co := ck.of_isClosed_subset isClosed_closure (closure_minimal cover ck.isClosed)
  have ci := co.of_isClosed_subset isClosed_closure (nest.trans subset_closure)
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  obtain ⟨symm,_,_⟩ := pressure_energy oi oo axis ci co nest B L M
    (fun x => (values hv) x.1) (fun x => (values hv) x.2) r₁ (fun y => s₂ y.2)
    (fun x => (reg₁ x.1).1.continuous) (fun x => (reg₂ x.2).1.continuous)
    l (fun _ _ => rfl) shape rows shift pl
    (fun x => ⟨(reg₁ x.1).2.1,(reg₁ x.1).2.2⟩)
    (fun x => ⟨(reg₂ x.2).2.1,(reg₂ x.2).2.2⟩)
    (fun x e f => Prod.ext (faithful₁ _ e) (faithful₂ _ f))
    (fun y => ct y.1) (fun y => cu y.2)
  have form (x z) : pressureForm B L M x z = l * totalEnergy (shape x) (shape z) := by
    change -B x ((L - M) z) = _
    rw [shifted_energy oi oo axis ci co nest B L M
      (fun x => values hv x.1) (fun x => values hv x.2) r₁ (fun y => s₂ y.2)
      (fun x => (reg₁ x.1).1.continuous) (fun x => (reg₂ x.2).1.continuous)
      l (fun _ _ => rfl) shape rows shift, neg_mul, neg_neg]
    rfl
  refine DerivativeBounds.of_surface_pair (s := r+1) (by omega) i o oi oo axis ci co nest
    shape pl form symm pc ?_ ?_
  · intro n j k
    rw [trialMatrix,form]
    exact decay n j k
  · intro y
    obtain ⟨w,hw⟩ := area_load hs i ai l y.1
    obtain ⟨v,hv'⟩ := area_load hs o ao l y.2
    refine ⟨fun b => if b then synthesis r v else synthesis r w, ‖w‖^2 + ‖v‖^2,
      by positivity,?_,?_,?_⟩
    · rintro (_|_) <;> exact synthesis_continuous hs _
    · intro x
      change l * (weightedRow i (synthesis (r+1) x.1) (fun z => t.row z y.1) +
        weightedRow o (synthesis (r+1) x.2) (fun z => u.row z y.2)) = _
      simp_rw [trow,urow,mul_add,hw,hv']
      rfl
    · intro n
      exact add_le_add (loadMass_synthesis hs _ w) (loadMass_synthesis hs _ v)

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
