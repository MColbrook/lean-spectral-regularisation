module

public import SpectralRegularisation.Implementation.PhaseRealFloorWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseRealFloorExecution
open DeterministicSpectralRegularisation NLANaturalDecoder NLAPhaseRealFloor

theorem width_loop (M : ℕ) (initial : MachineState) (remaining j : ℕ) (s : MachineState)
    (hSum : j+remaining=Nat.clog 2 (M+1)) (hpc : s.pc=8) (h : WidthInv M initial j s) :
    ∃ final,execute floorProgram (3*remaining+1) s=some final ∧
      final.pc=11 ∧ WidthInv M initial (Nat.clog 2 (M+1)) final := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j=Nat.clog 2 (M+1) := by omega
    have hStop : s.registers 0<s.registers 1 := by
      rw [h.encoded,h.width,hj]
      exact_mod_cast width_limit M
    refine ⟨{s with pc:=11},?_,rfl,?_⟩
    · simp [execute,step,floorProgram,hpc,hStop]
    · change WidthInv M initial (Nat.clog 2 (M+1)) s
      simpa only [hj] using h
  | succ remaining ih =>
    have hj : j<Nat.clog 2 (M+1) := by omega
    have hNeed : ¬s.registers 0<s.registers 1 := by
      rw [h.encoded,h.width]
      apply not_lt_of_ge
      exact_mod_cast width_before M j hj
    have he:=double_execute s hpc h.one hNeed
    have hi : WidthInv M initial (j+1) (doubledState s) := by
      change WidthInv M initial (j+1) (widthDoubled s)
      exact widthDoubled_invariant M j initial s h
    obtain ⟨final,hf,hp,hInv⟩:=ih (j+1) (doubledState s) (by omega) rfl hi
    refine ⟨final,?_,hp,hInv⟩
    rw [show 3*(remaining+1)+1=3+(3*remaining+1) by omega,execute_add,he,Option.bind_some]
    exact hf

theorem bridge_invariant (M : ℕ) (x : ℝ) (initial s : MachineState)
    (h : WidthInv M initial (Nat.clog 2 (M+1)) s)
    (hX : initial.registers 20=x) (hx : 0≤x) (hxUpper : x<(M+1:ℕ)) :
    RealBitInv x initial (Nat.clog 2 (M+1)) (bitReadyState s) := by
  have hxState : s.registers 20=x := (h.highRegisters 20 (by omega)).trans hX
  have hc : Common initial (bitReadyState s) := by
    apply common_transfer initial s _ h.toCommonData
    · intro i hi;rfl
    · intro i hi
      have hne : i≠0 := by rcases hi with rfl|hi <;> omega
      simp [bitReadyState,Function.update_of_ne hne]
    · rfl
  have hPow : (M+1:ℕ)≤2^Nat.clog 2 (M+1) := Nat.le_pow_clog (by decide) _
  have hPowR : ((M+1:ℕ):ℝ)≤(2:ℝ)^Nat.clog 2 (M+1) := by exact_mod_cast hPow
  refine ⟨hc,h.fuel,h.width,?_,?_,?_⟩
  · change x=(s.indices 1:ℝ)*s.registers 1+s.registers 20
    rw [h.accum,Nat.cast_zero,zero_mul,zero_add,hxState]
  · simpa [bitReadyState,hxState] using hx
  · simpa [bitReadyState,hxState] using hxUpper.trans_le hPowR

theorem bits_loop (x : ℝ) (initial : MachineState) (remaining : ℕ) (s : MachineState)
    (hpc : s.pc=12) (h : RealBitInv x initial remaining s) :
    ∃ ticks final,execute floorProgram ticks s=some final ∧
      final.pc=20 ∧ ticks≤8*remaining+1 ∧ RealBitInv x initial 0 final := by
  induction remaining generalizing s with
  | zero =>
    refine ⟨1,{s with pc:=20},?_,rfl,by omega,?_⟩
    · simp [execute,step,floorProgram,hpc,h.fuel,h.zero]
    · exact h
  | succ remaining ih =>
    by_cases hLow : s.registers 0<s.registers 1/2
    · have he:=low_execute s remaining hpc h.fuel h.zero h.one h.two h.realTwo hLow
      obtain ⟨t,f,hf,hp,ht,hInv⟩:=ih (lowState s remaining) rfl
        (low_invariant x remaining initial s h hLow)
      refine ⟨6+t,f,?_,hp,by omega,hInv⟩
      rw [execute_add,he,Option.bind_some]
      exact hf
    · have he:=high_execute s remaining hpc h.fuel h.zero h.one h.two h.realTwo hLow
      obtain ⟨t,f,hf,hp,ht,hInv⟩:=ih (highState s remaining) rfl
        (high_invariant x remaining initial s h hLow)
      refine ⟨8+t,f,?_,hp,by omega,hInv⟩
      rw [execute_add,he,Option.bind_some]
      exact hf

theorem floorProgram_correct (M : ℕ) (x : ℝ) (s : MachineState)
    (hpc : s.pc=0) (hM : s.indices 37000=M) (hX : s.registers 20=x)
    (hx : 0≤x) (hxUpper : x<(M+1:ℕ)) :
    ∃ ticks final q,execute floorProgram ticks s=some final ∧ Halted floorProgram final ∧
      final.pc=20 ∧ ticks≤11*Nat.clog 2 (M+1)+11 ∧ final.indices 1=q ∧ q≤M ∧
      (q:ℝ)≤x ∧ x<(q:ℝ)+1 ∧ final.memory=s.memory ∧
      (∀ i : ℕ, 5 ≤ i → final.indices i=s.indices i) ∧
      (∀ i : ℕ, 4 ≤ i → final.registers i=s.registers i) := by
  have hEnc : (encodedState s).registers 0=(M:ℝ) := by simp [encodedState,hM]
  have hInv : WidthInv M (encodedState s) 0 (readyState s) := by
    change WidthInv M (encodedState s) 0 (widthReady (encodedState s))
    exact widthReady_invariant M (encodedState s) hEnc
  obtain ⟨w,hw,hpw,hWidth⟩:=width_loop M (encodedState s) (Nat.clog 2 (M+1)) 0
    (readyState s) (by omega) rfl hInv
  have hInput : (encodedState s).registers 20=x := by simpa [encodedState] using hX
  have hBits:=bridge_invariant M x (encodedState s) w hWidth hInput hx hxUpper
  obtain ⟨t,f,hf,hpf,ht,hFinal⟩:=bits_loop x (encodedState s) (Nat.clog 2 (M+1))
    (bitReadyState w) rfl hBits
  have he : execute floorProgram (8+(3*Nat.clog 2 (M+1)+1)+1+t) s=some f := by
    rw [execute_add,execute_add,execute_add,setup_execute s hpc,Option.bind_some,
      hw,Option.bind_some,bridge_execute w hpw,Option.bind_some]
    exact hf
  let q:=f.indices 1
  have hReconstruction : x=(q:ℝ)+f.registers 0 := by
    simpa only [hFinal.width,pow_zero,mul_one] using hFinal.reconstruction
  have hUpper : f.registers 0<1 := by simpa only [pow_zero] using hFinal.upper
  have hqLo : (q:ℝ)≤x := by linarith [hFinal.lower]
  have hqHi : x<(q:ℝ)+1 := by linarith
  have hqM : q≤M := by
    have hq : (q:ℝ)<((M+1:ℕ):ℝ) := hqLo.trans_lt hxUpper
    have : q<M+1 := by exact_mod_cast hq
    omega
  refine ⟨8+(3*Nat.clog 2 (M+1)+1)+1+t,f,q,he,?_,hpf,by omega,rfl,hqM,hqLo,hqHi,
    hFinal.memoryFrame,?_,?_⟩
  · simp [Halted,floorProgram,hpf]
  · intro i hi
    exact hFinal.metadata i hi
  · intro i hi
    have hf:=hFinal.highRegisters i hi
    simpa [encodedState,Function.update_of_ne (by omega : i≠0)] using hf

end NLAPhaseRealFloorExecution
