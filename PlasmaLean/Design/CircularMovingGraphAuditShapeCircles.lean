/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeRows
public import PlasmaLean.Design.CircularMovingGraphAuditShapeExterior
public import PlasmaLean.Design.CircularWireSelection

/-! # Pressure tests from the physical circular filaments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

variable {l p q : ℝ} {j : loopSpan K n μ}

abbrev unit (μ : ℝ) (n : ℕ) {c : ℝ → Space} (ok : LoopOK K c) :=
  unitJet (K := K) (n := n) (μ := μ) le_rfl ok

/-- Only round filaments are tested, some of arbitrarily small radius.
No dipole is added as an independent hypothesis. -/
theorem dipole_test (Q : loopSpan K n μ →L[ℝ] ℝ)
    (circlesZero : ∀ c : ℝ → Space, ∀ ok : LoopOK K c, Round c → Q (unit μ n ok) = 0)
    (z : CoilControl.Frame K) : Q (dipoleJet le_rfl z) = 0 := by
  apply (show closure (Submodule.span ℝ (incident (circles (K := K) (n := n) (μ := μ)
      le_rfl)) : Set (loopSpan K n μ)) ⊆ (Q.ker : Set (loopSpan K n μ)) from ?_)
    (circle_span le_rfl z)
  apply closure_minimal _ Q.isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨s,⟨c,ok,rfl,rd⟩,rfl⟩
  have e : (restrictedSource (n := n) (μ := μ) le_rfl c ok).field 0 = unit μ n ok := by
    apply Subtype.ext
    let r := restrictedSource (n := n) (μ := μ) le_rfl c ok
    have v := restricted_field (n := n) (μ := μ) le_rfl c ok (mem_of_mem_nhds r.safe)
    simpa [r,unit,unitJet] using v
  dsimp only
  rw [e]
  exact circlesZero c ok rd

namespace Values

variable (v : Values i o j)

/-- Tangency of the differentiated incident field on the fixed sheet. -/
def incident (a : loopSpan K n μ → HarmonicSide (core o.R o.z)ᶜ) (l : ℝ) :=
    (∀ w, MemLp (a w).Y 2 (volume.restrict (core o.R o.z)ᶜ)) ∧
    (∀ w q, ∃ y, fderiv ℝ o.toTestFace.map q y =
      (l⁻¹ • loop_field w + (a w).Y) (o.toTestFace.map q)) ∧
    ∀ w, i.FieldChange tr v.A v.B (incidentPath Pair j w) 0 ∧
      o.FieldChange tr v.C v.D (incidentPath Pair j w) (l⁻¹ • loop_field w + (a w).Y)

theorem exterior (oo : o.Outward (core o.R o.z))
    (cover : core o.R o.z ⊆ K) (small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1)
    (po : ∀ a u, 0 < o.R a u) (hp : 0 < μ) (pl : 0 < l) (p q : ℝ)
    {a : loopSpan K n μ → HarmonicSide (core o.R o.z)ᶜ} (inc : v.incident a l)
    (x : Pair) (y : ShapeDerivative i o (synthesis 19 x.1) (synthesis 19 x.2))
    (van : ∀ c : ℝ → Space, ∀ ok : LoopOK K c, Round c →
      areaPair i o l x (incidentPart (v.pressure l p q) j (unit μ n ok)) = 0) :
    synthesis 19 x.2 = 0 := by
  have cp : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have im : range o.toTestFace.map ⊆ K := by
    have cov := closure_minimal cover cp.isClosed
    rw [o.closure_core_eq oo] at cov
    exact subset_union_right.trans cov
  obtain ⟨dp,ct⟩ := loop_directions i o j pl v.A v.B v.C v.D im (link_ok small)
    a inc.1 inc.2.2
  let Q := (⟨areaPair i o l x,pairing_right (r := 18) (by norm_num) i o l x⟩ : Pair →L[ℝ] ℝ).comp
      (incidentPart (v.pressure l p q) j)
  refine exterior_detect oo cover small po hp y (synthesis_smooth (by norm_num) x.2)
    (synthesis_periodic x.2) ?_ ?_
  · intro z
    obtain ⟨g,mg,hg⟩ := dp z
    have off : z.centre ∉ range o.toTestFace.map := fun m => z.outside (im m)
    have normal (r) : ⟪(dipole μ z.centre z.u z.v + g.Y) (o.toTestFace.map r),o.N r⟫ = 0 := by
      let w := dipoleJet (K := K) (n := n) (μ := μ) le_rfl z
      obtain ⟨e,ev⟩ := inc.2.1 w r
      have he := o.normal r e
      rw [ev,((inc.2.2 w).2.2 r).unique (hg.2.2 r)] at he
      simpa only [Pi.smul_apply,real_inner_smul_left,mul_eq_zero,inv_eq_zero,
        pl.ne',false_or] using he
    exact ⟨Correction.of_normal off g mg normal,
      (v.response pl p q hg x).trans (dipole_test Q van z)⟩
  · obtain ⟨φ,c,e⟩ := ct
    exact ⟨φ,c,(v.response pl p q e x).trans (van _ _ link_round)⟩

end Values

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
