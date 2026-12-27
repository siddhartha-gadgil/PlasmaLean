/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorTori

/-! # Uniform angular path control for the perturbed section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {ι : Type*} {l : Filter ι} {B : ι → Space → Space} {B₀ : Space → Space}
  {U V : Set Space} {y : ℝ → Plane}

theorem track_near {ε : ℝ} (pe : 0 < ε) {a : Plane} (path : Path B₀ (2*π) a y) (v₀ : VacuumField U B₀)
    (ov : IsOpen V) (mu : ∀ t ∈ Icc (-(2*π)) (2*π), point (t,y t) ∈ U)
    (mv : ∀ t ∈ Icc (-(2*π)) (2*π), point (t,y t) ∈ V)
    (pos : ∀ t ∈ Icc (-(2*π)) (2*π), 0 < angular t (B₀ (point (t,y t))))
    (vac : ∀ᶠ i in l, VacuumField V (B i)) (val : TendstoUniformlyOn B B₀ l V)
    (der : TendstoUniformlyOn (fun i => fderiv ℝ (B i)) (fderiv ℝ B₀) l V)
    {z : ι → Plane} (hz : Tendsto z l (𝓝 a)) :
    ∀ᶠ i in l, ∀ t ∈ Icc (-(2*π)) (2*π), dist (track (B i) (z i) t) (y t) < ε := by
  have pt := two_pi_pos.le
  let v := fun t => speedOf B₀ t (y t)
  have d (t) (ht : t ∈ Icc (-(2*π)) (2*π)) : HasDerivAt y (v t) t := (path.2 t ht).1
  have cv : ContinuousOn v (Icc (-(2*π)) (2*π)) := by
    intro t ht
    exact ((path.2 t ht).2.continuousAt.comp (f := fun s => (s,y s))
      (continuousAt_id.prodMk (d t ht).continuousAt)).continuousWithinAt
  obtain ⟨Y,cY,eq,dY⟩ := extend_path pt d cv
  have e0 : Y 0 = a := (eq (show (0:ℝ) ∈ Icc (-(2*π)) (2*π) from ⟨neg_nonpos.mpr pt,pt⟩)).trans path.1
  have sy (t) (_ : t ∈ Icc (-(2*π)) (2*π)) := cY.contDiffAt (x := t)
  have dy (t) (ht : t ∈ Icc (-(2*π)) (2*π)) : HasDerivAt Y (speedOf B₀ t (Y t)) t := by
    rw [eq ht]
    exact dY t ht
  have u (t) (ht : t ∈ Icc (-(2*π)) (2*π)) : point (t,Y t) ∈ U := by rw [eq ht]; exact mu t ht
  have m (t) (ht : t ∈ Icc (-(2*π)) (2*π)) : point (t,Y t) ∈ V := by rw [eq ht]; exact mv t ht
  have p (t) (ht : t ∈ Icc (-(2*π)) (2*π)) : 0 < angular t (B₀ (point (t,Y t))) := by
    rw [eq ht]; exact pos t ht
  obtain ⟨near,r,pr,good⟩ := near_speed sy v₀ ov u m p vac val der
  obtain ⟨X,tr⟩ := near.track pt
  obtain ⟨δ,pδ,close⟩ := tr _ (lt_min pr pe)
  have lim : Tendsto (fun i => -Y 0 + z i) l (𝓝 0) := by simpa [e0] using hz.const_add (-Y 0)
  filter_upwards [vac,good,close,lim.eventually (ball_mem_nhds _ pδ)] with i vi gi ti hi
  have tq := ti _ (show ‖-Y 0 + z i‖ < δ by simpa using hi)
  let f := X i (-Y 0 + z i)
  let b := fun t => Y t + f t
  have b0 : b 0 = z i := by
    have e : f 0 = -Y 0 + z i := tq.1
    simp [b,e]
  have path' : Path (B i) (2*π) (z i) b := by
    refine ⟨b0,?_⟩
    intro t ht
    obtain ⟨da,ha⟩ := tq.2 t ht
    have ok := gi t ht (f t) (by simpa [f] using (lt_min_iff.mp ha).1.le)
    refine ⟨?_,speed_smooth ?_ ok.2⟩
    · simpa [shifted,b,f,Pi.add_def] using (dy t ht).add da
    · exact (vi.contDiffOn.contDiffAt (ov.mem_nhds ok.1)).of_le (by norm_num)
  intro t ht
  rw [track_eq path' ht,← eq ht]
  simpa [b,f,dist_eq_norm] using (lt_min_iff.mp (tq.2 t ht).2).2

end Persist
end PlasmaLean.Circular.Construction.Flow
