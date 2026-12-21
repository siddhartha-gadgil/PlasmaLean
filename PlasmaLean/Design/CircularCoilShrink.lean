/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilRing
public import PlasmaLean.Design.CircularCoilRestricted

/-! # Dipole approximation in every finite jet norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

/-- The dipole is defined by smooth continuation of the scaled loop away from
its centre. No value at the singular point is used. -/
def dipole (μ : ℝ) (y u v : Space) : Space → Space :=
  divided (angularField μ y u v) 0

theorem dipole_value (μ : ℝ) (y u v : Space) {x : Space} (hx : x ≠ y) :
    dipole μ y u v x = (-μ/4) • (fderiv ℝ inverseCube (x-y) (cross u v)) := by
  simp only [dipole,divided,ite_true,(angular_derivative μ y u v hx).deriv,smul_smul,
    smul_neg,← neg_smul]
  congr 1
  field_simp

variable {K : Set Space} [CompactSpace ↥K] {y u v : Space}

theorem ring_regular {r : ℝ} (hr : 0 < r) (ind : LinearIndependent ℝ ![u,v]) (t : ℝ) :
    deriv (ringPath y u v r) t ≠ 0 := by
  rw [ring_deriv]
  apply smul_ne_zero hr.ne'
  intro h
  let b := ![-sin t,cos t]
  have z : ∑ i, b i • (![u,v] i) = 0 := by
    simpa only [Fin.sum_univ_two,b,Matrix.cons_val_zero,Matrix.cons_val_one] using h
  have eq := Fintype.linearIndependent_iff.mp ind b z
  have hs : -sin t = 0 := eq 0
  have hc : cos t = 0 := eq 1
  have h1 := sin_sq_add_cos_sq t
  simp [neg_eq_zero.mp hs,hc] at h1

theorem small_rings (hy : y ∉ K) (ind : LinearIndependent ℝ ![u,v]) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), LoopOK K (ringPath y u v r) := by
  have cp : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  filter_upwards [self_mem_nhdsWithin,
    (ring_avoids cp hy u v).filter_mono nhdsWithin_le_nhds] with r hr sep
  exact ⟨ring_smooth _ _ _ _,ring_periodic _ _ _ _,
    fun _ _ e => ring_injective (show 0 < r from hr) ind e,sep,ring_regular hr ind⟩

theorem ring_limit (μ : ℝ) (n : ℕ) (hy : y ∉ K) (ind : LinearIndependent ℝ ![u,v]) :
    Tendsto (fun r : ℝ => (r⁻¹*r⁻¹) •
      jet K n (filamentField μ 1 (ringPath y u v r) 0 (2*π)))
      (𝓝[>] 0) (𝓝 (jet K n (dipole μ y u v))) := by
  have c := jet_continuous (K := K) n (f := divided (angularField μ y u v)) (a := 0)
    (fun x hx => divided_regular μ y u v (fun e => hy (e ▸ hx)))
  apply (c.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,small_rings hy ind] with r hr ok
  have nz := (show 0 < r from hr).ne'
  rw [← jet_smul n (ok.smooth μ 1)]
  congr 1
  funext x
  simp only [divided,nz,↓reduceIte]
  rw [ring_field,smul_smul,mul_assoc,inv_mul_cancel₀ nz,mul_one]
  rfl

theorem dipole_in_span {n : ℕ} {μ : ℝ} {V : Submodule ℝ (Jet K n)}
    (incl : loopSpan K n μ ≤ V) (hy : y ∉ K) (ind : LinearIndependent ℝ ![u,v])
    {d : V} (eq : (d : Jet K n) = jet K n (dipole μ y u v)) :
    d ∈ closure (Submodule.span ℝ (incident (restrictedLoops incl)) : Set V) := by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,mem_preimage,eq]
  apply mem_closure_of_tendsto (ring_limit μ n hy ind)
  filter_upwards [small_rings hy ind] with r ok
  obtain ⟨w,hw,e⟩ := restricted_incident incl _ ok
  refine ⟨(r⁻¹*r⁻¹) • w,Submodule.smul_mem _ _ (Submodule.subset_span hw),?_⟩
  rw [Submodule.coe_smul_of_tower,e]

end PlasmaLean.Circular.CoilControl
