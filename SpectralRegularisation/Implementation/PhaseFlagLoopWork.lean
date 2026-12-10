module

public import SpectralRegularisation.Implementation.PhaseFlagPreparationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagLoop
open DeterministicSpectralRegularisation NLAPhaseFlagProgram NLAPhaseFlagInvariant
open NLAPhaseFlagRowCaller NLAPhaseFlagRowProgram NLAScalarNodeAvoidance

def SourceRows (s : MachineState) (source count : ℕ) (a b : ℕ → ℂ) : Prop :=
  ∀ j : ℕ, j<count → s.memory (source+4*j)=(a j).re ∧
    s.memory (source+4*j+1)=(a j).im ∧ s.memory (source+4*j+2)=(b j).re ∧
    s.memory (source+4*j+3)=(b j).im

theorem row_body (initial : MachineState) (M count source base : ℕ) (D : ℝ)
    (a b : ℕ → ℂ) (hD : 1≤D) (hSpacing : 2*(M:ℝ)≤D)
    (hBefore : source+4*count≤base) (hRows : SourceRows initial source count a b)
    (j : ℕ) (s : MachineState) (hj : j<count) (hp : s.pc=15)
    (hCounter : s.indices 37022=j) (hCount : s.indices 37023=count) (hOne : s.indices 37026=1)
    (hInv : Invariant initial M count source base D a b j s) :
    ∃ ticks f, execute phaseProgram ticks {s with pc:=16}=some f ∧
      ticks≤11*Nat.clog 2 (M+1)+80 ∧ phaseProgram[f.pc]?=some bump ∧
      f.indices 37022=j ∧ f.indices 37023=count ∧ f.indices 37026=1 ∧
      Invariant initial M count source base D a b (j+1) (countedLoopBump f 37022 37026 15) := by
  have p:=hInv.1
  have frame:=hInv.2.1
  obtain ⟨ra,ia,rb,ib⟩:=hRows j hj
  have r0:=source_word initial s M count source base j 0 frame hBefore hj (by omega)
  have r1:=source_word initial s M count source base j 1 frame hBefore hj (by omega)
  have r2:=source_word initial s M count source base j 2 frame hBefore hj (by omega)
  have r3:=source_word initial s M count source base j 3 frame hBefore hj (by omega)
  have h0 : s.memory (source+4*j)=(a j).re := by
    calc
      s.memory (source+4*j)=initial.memory (source+4*j) := by simpa using r0
      _=(a j).re := ra
  have h1 : s.memory (source+4*j+1)=(a j).im := r1.trans ia
  have h2 : s.memory (source+4*j+2)=(b j).re := r2.trans rb
  have h3 : s.memory (source+4*j+3)=(b j).im := r3.trans ib
  obtain ⟨t,f,q,he,hs,hpf,ht,hq,hqM,hflag,hpasses,hmem,hout,hi,hr⟩:=
    rowProgram_in_caller beforeRow mappedScan bump M base source j D hD hSpacing (a j) (b j)
      {s with pc:=16} (by simp [beforeRow_length]) p.bound p.base_eq p.source_eq hCounter p.scale h0 h1 h2 h3
  change execute phaseProgram t {s with pc:=16}=some f at he
  change phaseProgram[f.pc]?=some bump at hs
  refine ⟨t,f,he,ht,hs,?_,?_,?_,?_⟩
  · exact (hi 37022 (by omega) (by decide) (by decide) (by decide)).trans hCounter
  · exact (hi 37023 (by omega) (by decide) (by decide) (by decide)).trans hCount
  · exact (hi 37026 (by omega) (by decide) (by decide) (by decide)).trans hOne
  · have hInv':=invariant_same_data initial s {s with pc:=16} M count source base j D a b hInv rfl rfl rfl
    exact invariant_next initial {s with pc:=16} f M count source base j q D a b hInv' hpasses hmem hout hi hr

theorem loop_correct (initial : MachineState) (M count source base : ℕ) (D : ℝ)
    (a b : ℕ → ℂ) (hD : 1≤D) (hSpacing : 2*(M:ℝ)≤D)
    (hBefore : source+4*count≤base) (hRows : SourceRows initial source count a b)
    (s : MachineState) (hp : s.pc=15) (hCounter : s.indices 37022=0)
    (hInv : Invariant initial M count source base D a b 0 s) :
    ∃ ticks f,execute phaseProgram ticks s=some f ∧ f.pc=114 ∧
      ticks≤count*(11*Nat.clog 2 (M+1)+82)+1 ∧
      Invariant initial M count source base D a b count f := by
  have hbdy:=row_body initial M count source base D a b hD hSpacing hBefore hRows
  obtain ⟨t,f,he,hpf,hfCounter,hfCount,hfOne,hfi,ht⟩:=
    countedLoop_execution_at phaseProgram 37022 37023 37026 15 16 114 count
      (11*Nat.clog 2 (M+1)+80) (by decide) (by decide) guard_fetched
      (Invariant initial M count source base D a b) hbdy count 0 s (by omega)
      hp hCounter hInv.1.count_eq hInv.1.one hInv
  have hfinal:=invariant_same_data initial {f with pc:=15} f M count source base count D a b hfi rfl rfl rfl
  refine ⟨t,f,he,hpf,?_,hfinal⟩
  simpa [Nat.add_assoc] using ht

end NLAPhaseFlagLoop
