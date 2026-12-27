/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlResponse
public import PlasmaLean.Design.CircularMovingControlDerivative
public import PlasmaLean.Design.CircularMovingControlCorrection

/-! # Equilibrium from field derivatives along fixed faces -/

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

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂]



open SmoothBoundary

open TraceProduct

def FieldChange {E Y P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : TraceProduct E Y) (a b : P → E) (r : ℝ → P) (A : Space → Space) :=
  (∀ z, HasDerivAt (fun s => t.field z (a (r s))) ((0 : Space → Space) (i.toTestFace.map z)) 0) ∧
  (∀ z, HasDerivAt (fun s => t.field z (b (r s))) (A (i.toTestFace.map z)) 0)

/-- A derivative with the prescribed projection onto the reference field suffices
for the pressure row. -/
def ProjectedChange {E Y P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : TraceProduct E Y) (a b : P → E) (r : ℝ → P) (A : Space → Space) :=
  ∃ B : Space → Space, i.FieldChange t a b r B ∧
    ∀ z, ⟪B (i.toTestFace.map z),i.Y (i.toTestFace.map z)⟫ =
      ⟪A (i.toTestFace.map z),i.Y (i.toTestFace.map z)⟫

theorem FieldChange.projected {E Y P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {t : TraceProduct E Y} {a b : P → E} {r : ℝ → P} {A : Space → Space}
    (h : i.FieldChange t a b r A) : i.ProjectedChange t a b r A :=
  ⟨A,h,fun _ => rfl⟩

theorem control_equilibrium {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {h : V} (hp : 0 < μ) {l p q : ℝ} (pl : 0 < l)
    (t : TraceProduct E₁ Y₁) (u : TraceProduct E₂ Y₂)
    (a b : ((X₁ × X₂) × ℝ) × V → E₁) (d e : ((X₁ × X₂) × ℝ) × V → E₂)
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
    (B : (X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₂) →ₗ[ℝ] ℝ)
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0) (inj : Function.Injective B)
    (val₁ : X₁ → Label) (val₂ : X₂ → Label)
    (faithful₁ : ∀ x, val₁ x = 0 → x = 0) (faithful₂ : ∀ x, val₂ x = 0 → x = 0)
    (reg₁ : ∀ x, ContDiff ℝ 2 (val₁ x) ∧
      (∀ s t, val₁ x (s+2*π,t) = val₁ x (s,t)) ∧ ∀ s t, val₁ x (s,t+2*π) = val₁ x (s,t))
    (reg₂ : ∀ x, ContDiff ℝ 2 (val₂ x) ∧
      (∀ s t, val₂ x (s+2*π,t) = val₂ x (s,t)) ∧ ∀ s t, val₂ x (s,t+2*π) = val₂ x (s,t))
    (ct : ∀ y, Continuous fun z => t.row z y) (cu : ∀ y, Continuous fun z => u.row z y)
    (atZero : val₂ 0 = 0)
    (pos : ∀ a u, 0 < i.R a u) {f : Space → ℝ}
    (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (jump₁ : i.BaseJump l μ p q) (jump₂ : o.BaseJump l μ q 0)
    (ref₁ : t.Reference i a b (0,h)) (ref₂ : u.Reference o d e (0,h))
    (area : ∀ x y, B x y = l * (weightedRow i (val₁ x.1) (fun z => t.row z y.1) +
      weightedRow o (val₂ x.2) (fun z => u.row z y.2)))
    (shape : ∀ x : X₁ × X₂, ShapeDerivative i o (val₁ x.1) (val₂ x.2))
    (shellReg : ∀ x, ContDiffOn ℝ 2 (shape (x,0)).shell.Y O)
    (motion₁ : ∀ x, t.PressurePath i a b (shapePath h x) (val₁ x.1)
      (shape x).innerSide.Y (shape x).shell.Y)
    (motion₂ : ∀ x, u.PressurePath o d e (shapePath h x) (val₂ x.2)
      (shape x).shell.Y (shape x).outside.Y)
    (outPos : ∀ a u, 0 < o.R a u) (cover : core o.R o.z ⊆ K)
    (realize : ∀ᶠ w : ((X₁ × X₂) × ℝ) × V in 𝓝 (0,h),
      ∀ (U : Set Space) (Y : Space → Space), K ⊆ U → VacuumField U Y →
      (w.2 : Jet K n) = jet K n Y →
      Nonempty (TraceVacuum l (w.2 : Jet K n)
        (fun r => t.field r (a w)) (fun r => t.field r (b w))
        (fun r => u.field r (d w)) (fun r => u.field r (e w))))
    {W : Set (((X₁ × X₂) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    let F := fun w => (t.residual (μ*(p-q)/l^2) a b w,u.residual (μ*(q-0)/l^2) d e w)
    let L := shapePart F h
    PressureEstimates L B →
    i.ProjectedChange t a b (periodPath (X₁ × X₂) h) (l⁻¹ • (longitudeField + gradient f)) →
    let change := fun (w : V) (A : Space → Space) =>
      i.FieldChange t a b (incidentPath (X₁ × X₂) h w) 0 ∧
      o.FieldChange u d e (incidentPath (X₁ × X₂) h w) (l⁻¹ • A)
    (∀ z : Frame K, ∃ g : HarmonicSide (core o.R o.z)ᶜ,
      MemLp g.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      change (dipoleJet incl z) (dipole μ z.centre z.u z.v + g.Y) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r,
        ⟪u.field r (e (incidentPath (X₁ × X₂) h (dipoleJet incl z) s)),o.N r⟫ = 0) →
    (∃ φ : Space → ℝ, (∀ r, ContDiffAt ℝ 1 φ (o.toTestFace.map r)) ∧
      change (unitJet incl (link_ok (fun x hx => thin x (subset_closure (inc hx)))))
        (linkField μ 1 + gradient φ))
    → ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (amps : Fin N → ℝ) (x₁ : X₁) (x₂ : X₂) (s : ℝ) (z : V),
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
  intro F L est lon change test link
  let D := incidentPart F h
  have hf : ContDiffAt ℝ 1 F (0,h) :=
    (t.smooth _ ca cb).prodMk (u.smooth _ cd ce)
  have input (w : V) (A : Space → Space) (hw : change w A) (x : X₁ × X₂) :
      o.pressureResponse (val₂ x.2) A = B x (D w) := by
    have zero : (fun z => t.row z (D w).1) = 0 := by
      funext z
      have hz := incident_row F h t i a b (μ*(p-q)/l^2) (ContinuousLinearMap.fst ℝ Y₁ Y₂)
        hf (fun _ => rfl) ref₁ w (X := 0) (Y := 0) hw.1.1 hw.1.2 z
      exact hz.trans (by simp)
    rw [area,zero,show weightedRow i (val₁ x.1) 0 = 0 by simp [weightedRow],zero_add]
    exact o.control_response (reg₂ x.2).1.continuous (cu _) pl A
      (incident_row F h u o d e (μ*(q-0)/l^2) (ContinuousLinearMap.snd ℝ Y₁ Y₂)
        hf (fun _ => rfl) ref₂ w (X := 0) (Y := l⁻¹ • A) hw.2.1 hw.2.2)
  refine i.estimated_equilibrium incl cl hp pl t u a b d e ca cb cd ce hh
    s out cp radius thin sc vac inc o mark irr oi oo nest ran op sub B sep inj
    val₁ val₂ faithful₁ faithful₂ reg₁ reg₂ atZero pos reg jump₁ jump₂ ref₁ ref₂
    area shape shellReg motion₁ motion₂ outPos cover realize nw est ?_ ?_ ?_
  · intro x
    rw [area]
    simp only [atZero,show ∀ r, weightedRow o 0 r = 0 from fun _ => by simp [weightedRow],add_zero]
    obtain ⟨Y,dy,eq⟩ := lon
    apply i.control_response (reg₁ x).1.continuous (ct _) pl
    intro z
    refine (period_row F h t i a b (μ*(p-q)/l^2) (ContinuousLinearMap.fst ℝ Y₁ Y₂)
      hf (fun _ => rfl) ref₁ (X := 0) (Y := Y) dy.1 dy.2 z).trans ?_
    rw [eq z]
  · intro z b' hb x _
    obtain ⟨g,mg,hg,tan⟩ := test z
    have ck : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
    have cov := closure_minimal cover ck.isClosed
    have co := ck.of_isClosed_subset isClosed_closure cov
    have off : z.centre ∉ closure (core o.R o.z) := fun m => z.outside (cov m)
    have ax : circle 0 ∈ core o.R o.z := by
      obtain ⟨d,pd,go⟩ := oo
      exact mem_pathComponentIn_self
        (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pd,half_lt_self pd⟩ 0).1⟩)
    have outside : z.centre ∉ range o.toTestFace.map := by
      rw [o.closure_core_eq oo] at off
      exact fun m => off (Or.inr m)
    have normal (r) : ⟪(dipole μ z.centre z.u z.v + g.Y) (o.toTestFace.map r),o.N r⟫ = 0 := by
      have hd := HasDerivAt.inner ℝ (hg.2.2 r) (hasDerivAt_const (0:ℝ) (o.N r))
      have hc := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
        (show (fun s => ⟪u.field r (e (incidentPath (X₁ × X₂) h (dipoleJet incl z) s)),o.N r⟫)
          =ᶠ[𝓝 0] fun _ => 0 from tan.mono fun _ m => m r)
      simpa only [inner_zero_right,zero_add,Pi.smul_apply,
        real_inner_smul_left,mul_eq_zero,inv_eq_zero,pl.ne',false_or] using hd.unique hc
    obtain ⟨c,pa,pb⟩ := reg₂ x.2
    exact (o.correction_work oo ax co c ⟨pa,pb⟩ (shape x).outside (shape x).finite
      (shape x).outerTrace off hb (Correction.of_normal outside g mg normal)).trans
        (input _ _ hg x)
  · intro x _
    obtain ⟨φ,c,hφ⟩ := link
    exact ⟨φ,c,input _ _ hφ x⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
