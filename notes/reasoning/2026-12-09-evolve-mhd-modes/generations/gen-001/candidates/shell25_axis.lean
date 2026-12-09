-- evolve: parents = gen-000/large_oblique, gen-000/axes
-- evolve: strategy = rescale an axis to the recipient shell
def candidate : List FlowMode := [⟨3, 4, 1⟩, ⟨4, 3, 1⟩, ⟨0, 5, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 0 := by rfl
theorem score_value : modeScore candidate = 300 := by rfl
