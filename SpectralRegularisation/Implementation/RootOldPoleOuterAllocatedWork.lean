module

public import SpectralRegularisation.Implementation.RootOldPoleOuterLayoutWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! One actual allocated quadratic outer-product stage for the old-pole
update. The runtime input consists only of ordinary stored vector spans.
The fixed rank scheme is chosen before every dimension and input state. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleOuterAllocated
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree NLARootOldPoleOuterLayout NLAUniformThinProductProgram

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [program (setupAssignments q R),thinProductProgram scheme,program finishAssignments]

def size {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ :=
  ((sources scheme).map List.length).sum

def outerProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (size scheme)++[.halt]

structure Result (q R : ℕ) (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  output_pointer : final.indices 106200=initial.indices 31
  end_pointer : final.indices 106201=endPointer q R (initial.indices 0) (initial.indices 31)
  frontier : final.indices 31=final.indices 106201
  words : ∀ i j : Fin (initial.indices 0),
    readComplex final.memory (final.indices 106200) (i.val*initial.indices 0+j.val)=
      readComplex initial.memory (initial.indices 91094) i.val*
        readComplex initial.memory (initial.indices 91095) j.val
  memory : ∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a
  indices : ∀ i,1630 ≤ i → (i < 106200 ∨ 106300 ≤ i) → final.indices i=initial.indices i
  reals : ∀ r,9 ≤ r → final.registers r=initial.registers r

theorem result_pc_transfer {q R : ℕ} {initial final : MachineState}
    (h : Result q R initial final) (pc : ℕ) : Result q R initial {final with pc:=pc} := by
  exact {h with}

theorem program_halted {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hp : s.pc=size scheme) : Halted (outerProgram scheme) s := by
  have h:=instruction_at_prefix (chainCode (sources scheme) 0 (size scheme)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,outerProgram,hp,size] using h

theorem outerProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) (initial : MachineState) (hp : initial.pc=0)
    (hL : initial.indices 91094+2*initial.indices 0 ≤ initial.indices 31)
    (hR : initial.indices 91095+2*initial.indices 0 ≤ initial.indices 31) :
    ∃ ticks final,execute (outerProgram scheme) ticks initial=some final ∧
      Halted (outerProgram scheme) final ∧
      ticks ≤ (NLARootOldPoleOuterProduct.coefficient q R+21)*(initial.indices 0+1)^2 ∧
      Result q R initial final := by
  let loaded:=run (setupAssignments q R) initial
  obtain ⟨heSetup,hhSetup,_⟩:=program_correct (setupAssignments q R) initial hp
  have hValues:=setup_values q R initial
  have hRaw : NLAUniformThinProductSetup.RawInputs (initial.indices 0) 1
      (initial.indices 91094) (initial.indices 91095) (initial.indices 31) {loaded with pc:=0} := by
    exact {hValues.2.2.2.2 with}
  obtain ⟨t,middle,heProduct,hhProduct,_,hWords,ht,hm,hi,hr⟩:=
    NLARootOldPoleOuterProduct.thinProductProgram_width_one_correct scheme hq
      (initial.indices 0) (initial.indices 91094) (initial.indices 91095) (initial.indices 31)
      {loaded with pc:=0} rfl hRaw
  have hZero : middle.indices 106290=0 :=
    (hi 106290 (by decide)).trans hValues.2.2.2.1
  have hN : middle.indices 106210=initial.indices 0 :=
    (hi 106210 (by decide)).trans hValues.1
  have hOutput : middle.indices 106200=initial.indices 31 :=
    (hi 106200 (by decide)).trans hValues.2.1
  have hEnd : middle.indices 106201=endPointer q R (initial.indices 0) (initial.indices 31) :=
    (hi 106201 (by decide)).trans hValues.2.2.1
  let done:=run finishAssignments {middle with pc:=0}
  obtain ⟨heFinish,hhFinish,_⟩:=program_correct finishAssignments {middle with pc:=0} rfl
  have hDoneValues:=finish_values {middle with pc:=0} hZero
  have hDoneFrame:=finish_frame {middle with pc:=0}
  have hSetupFrame:=setup_frame q R initial
  have hDoneMemory : done.memory=middle.memory := hDoneFrame.1
  have hDoneOutput : done.indices 106200=initial.indices 31 :=
    (hDoneFrame.2.2 106200 (by decide) (by decide)).trans hOutput
  have hDoneEnd : done.indices 106201=endPointer q R (initial.indices 0) (initial.indices 31) :=
    (hDoneFrame.2.2 106201 (by decide) (by decide)).trans hEnd
  have hDoneFront : done.indices 31=endPointer q R (initial.indices 0) (initial.indices 31) :=
    hDoneValues.2.trans hEnd
  have hResult : Result q R initial done := by
    refine {
      dimension:=hDoneValues.1.trans hN
      output_pointer:=hDoneOutput
      end_pointer:=hDoneEnd
      frontier:=hDoneFront.trans hDoneEnd.symm
      words:=?_
      memory:=?_
      indices:=?_
      reals:=?_ }
    · intro i j
      rw [hDoneOutput,hDoneMemory]
      simpa only [loaded,run_memory] using hWords i j
    · intro address hAddress
      rw [hDoneMemory]
      have hFresh:=fresh_base_width_one (initial.indices 0) (initial.indices 91094)
        (initial.indices 91095) (initial.indices 31) hL hR
      have hWorkspace:=workspace_width_one q R (initial.indices 0) (initial.indices 91094)
        (initial.indices 91095) (initial.indices 31) hL hR
      have hOutputSpan:=end_covers_output q R (initial.indices 0) (initial.indices 31)
      have hFirst : address < initial.indices 31 ∨
          initial.indices 31+2*initial.indices 0*initial.indices 0 ≤ address := by
        rw [hDoneFront] at hAddress
        simp only [Nat.mul_assoc] at ⊢
        omega
      have hSecond : address < NLAUniformThinProductSetup.freshBase (initial.indices 0) 1
          (initial.indices 91094) (initial.indices 91095) (initial.indices 31) ∨
          NLAUniformThinProductGridInvariant.workspaceEnd q R (initial.indices 0) 1
            (initial.indices 91094) (initial.indices 91095) (initial.indices 31) ≤ address := by
        rw [hFresh,hWorkspace]
        rw [hDoneFront] at hAddress
        omega
      exact (hm address hFirst hSecond).trans (congrFun hSetupFrame.1 address)
    · intro i hLarge hPrivate
      exact (hDoneFrame.2.2 i (by omega) (by omega)).trans
        ((hi i hLarge).trans (hSetupFrame.2.2 i (Or.inr (by omega)) hPrivate))
    · intro r hLarge
      exact (congrFun hDoneFrame.2.1 r).trans
        ((hr r hLarge).trans (congrFun hSetupFrame.2.1 r))
  have hReset : {initial with pc:=0}=initial := by cases initial; simp_all
  have hFirst : execute (program (setupAssignments q R)) 16 {initial with pc:=0}=some loaded := by
    rw [hReset]
    exact heSetup
  have hTail : ChainExecution [program finishAssignments] middle (2+1+0) done :=
    .cons _ [] middle done done 2 0 heFinish hhFinish (.nil done)
  have hMiddle : ChainExecution [thinProductProgram scheme,program finishAssignments]
      loaded (t+1+(2+1+0)) done :=
    .cons _ _ loaded middle done t _ heProduct hhProduct hTail
  have hTrace : ChainExecution (sources scheme) initial (16+1+(t+1+(2+1+0))) done :=
    .cons _ _ initial loaded done 16 _ hFirst hhSetup hMiddle
  have hExec:=NLARootChargedChainEndpoint.chain_executes (sources scheme) (size scheme)
    (by simp [sources]) initial done (16+1+(t+1+(2+1+0))) hp hTrace
  have hSquare : 1 ≤ (initial.indices 0+1)^2 := one_le_pow₀ (by omega : 1 ≤ initial.indices 0+1)
  refine ⟨16+1+(t+1+(2+1+0)),{done with pc:=size scheme},hExec,
    program_halted scheme _ rfl,?_,result_pc_transfer hResult (size scheme)⟩
  nlinarith only [ht,hSquare]

end NLARootOldPoleOuterAllocated
end
