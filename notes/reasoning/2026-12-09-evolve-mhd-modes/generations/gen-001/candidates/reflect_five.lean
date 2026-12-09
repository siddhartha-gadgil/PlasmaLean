-- evolve: parents = gen-000/oblique
-- evolve: strategy = reflect one direction
def candidate : List FlowMode := [⟨1, 2, 1⟩, ⟨2, 1, 1⟩, ⟨1, -2, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 0 := by rfl
theorem score_value : modeScore candidate = 300 := by rfl
