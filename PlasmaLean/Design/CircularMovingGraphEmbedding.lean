/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEmbeddingCollar

/-! # Meridional graph embeddings from small Fourier displacements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Filter Topology



open Set Fields Real Forms Metric CoilControl CoilControl.SmoothBoundary
open Frequency

variable (i : CurvedFace) (pos : ∀ a u, 0 < i.R a u)
include pos

/-- Every periodic C² height inside the meridional collar is embedded.
No bound on its angular derivatives is needed. -/
theorem chart_embedding :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : Plane → ℝ, ContDiff ℝ 2 g → Periodic g →
      (∀ q, |g q| < δ) →
      EmbeddedTorus (fun a u => i.R a u + g (a,u) * i.meridionalR (a,u))
        (fun a u => i.z a u + g (a,u) * i.meridionalZ (a,u)) := by
  obtain ⟨δ,pδ,imm,sep⟩ := i.merTube_band pos
  refine ⟨δ,pδ,?_⟩
  intro g cg pg small
  have p := i.periodic_c2
  have r := i.meridionalR_periodic
  have z := i.meridionalZ_periodic
  refine ⟨⟨p.contDiff_R.add (cg.mul (i.meridionalR_smooth pos)),
    p.contDiff_z.add (cg.mul (i.meridionalZ_smooth pos)),?_,?_,?_,?_⟩,?_,?_⟩
  · intro a u
    rw [p.per_θ_R,pg.first,r.first]
  · intro a u
    rw [p.per_θ_z,pg.first,z.first]
  · intro a u
    rw [p.per_φ_R,pg.second,r.second]
  · intro a u
    rw [p.per_φ_z,pg.second,z.second]
  · intro q w eq
    rw [← i.chart_eq pos g] at eq
    exact i.emb.injective _ _ (sep _ _ (small q) (small w) q w eq).2
  intro q
  rw [← i.chart_eq pos g]
  have dt := ((i.merTube_smooth pos).differentiable one_ne_zero (g q,q)).hasFDerivAt
  have dg := (cg.differentiable (by norm_num) q).hasFDerivAt.prodMk (hasFDerivAt_id (𝕜 := ℝ) q)
  have dc : fderiv ℝ (i.chart g) q = _ := (dt.comp (f := fun y => (g y,id y)) q dg).fderiv
  rw [dc]
  intro v w e
  have eq := imm (g q) (small q) q e
  exact congrArg Prod.snd eq

omit pos in
/-- The synthesis majorant is independent of position on the torus. -/
theorem synthesis_small {s : ℕ} (hs : 4 ≤ s) {δ : ℝ} (pδ : 0 < δ) :
    ∀ᶠ x : ScalarModes in 𝓝 0, ∀ q, |synthesis s x q| < δ := by
  let M := ∑' k : FaceMode, 1 / R k 0 ^ 4
  have c : Continuous (fun x : ScalarModes => 2 * ‖x‖ * M) :=
    (continuous_const.mul continuous_norm).mul continuous_const
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds
    (show 2 * ‖(0 : ScalarModes)‖ * M < δ by simpa using pδ))] with x hx q
  apply lt_of_le_of_lt (Complex.abs_re_le_norm _) _
  apply lt_of_le_of_lt (norm_tsum_le_tsum_norm (harmonicTerm_sum hs x q).norm) _
  apply lt_of_le_of_lt ((harmonicTerm_sum hs x q).norm.tsum_le_tsum
    (fun k => harmonicTerm_bound hs x k q) (tail_summable.mul_left (2 * ‖x‖))) _
  rw [tsum_mul_left]
  exact hx

/-- Small normalized Fourier displacements give embedded meridional graphs. -/
theorem graph_embedding {s : ℕ} (hs : 6 ≤ s) :
    ∀ᶠ x : ScalarModes in 𝓝 0,
      EmbeddedTorus (fun a u => i.R a u + synthesis s x (a,u) * i.meridionalR (a,u))
        (fun a u => i.z a u + synthesis s x (a,u) * i.meridionalZ (a,u)) := by
  obtain ⟨δ,pδ,emb⟩ := i.chart_embedding pos
  filter_upwards [synthesis_small (by omega : 4 ≤ s) pδ] with x hx
  exact emb _ (synthesis_smooth (m := 2) hs x) (synthesis_periodic x) hx

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
