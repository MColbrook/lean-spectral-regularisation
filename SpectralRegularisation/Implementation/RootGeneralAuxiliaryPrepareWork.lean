module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryTableMeaningWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryTableKernelsWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Produce both shifted node vectors, the shared vector of ones, the negative
thin factor and the identity directly in allocated memory. The initial state
contains only the original node vectors and thin factors used in this call. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARootGeneralAuxiliaryProduct
  NLAFFTClientStoredCandidatePrefix NLAFFTClientResolventStoredSourceData NLAAuxiliaryCauchyNodes

def prepareSources : List Program :=
  [tableProgram 0 0 6 8 NLASourceAuxiliaryNodeProgram.nodeProgram,
   tableProgram 0 0 13 12 NLASourceAuxiliaryNodeProgram.nodeProgram,
   tableProgram 0 0 14 1 NLAComplexConstantFill.fillProgram,
   tableProgram 10 4 15 0 NLASourceWordNegation.negateProgram,
   tableProgram 0 0 16 0 NLAIdentityPaddingProgram.paddingProgram]
def prepareSize := programSize prepareSources
def prepareProgram : Program := chainCode prepareSources 0 prepareSize++[.halt]
def prepareClock (n r : ℕ) := 100*(n*n+1)+14*(n*r)+24*n+91

theorem prepare_tables {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (h : Book g s) (live : Live g) (raw : Raw g l z Q G s) :
    ∃ ticks f,execute prepareProgram ticks s=some f ∧ Halted prepareProgram f ∧
      ticks ≤ prepareClock g.n g.r ∧ Words g l z Q G f ∧ Book g f ∧ Prefix g.front s f ∧
      (∀ i, 128000 ≤ i → f.indices i=s.indices i) ∧ (∀ i, 32 ≤ i → f.registers i=s.registers i) := by
  obtain ⟨ta,a,ha,wa⟩:=table_nodes s pc h 6 8
  rw [h.front] at ha wa
  let a0:={a with pc:=0}
  have ba : Book g a0 := h.transfer ha.indices
  obtain ⟨tb,b,hb,wb⟩:=table_nodes a0 rfl ba 13 12
  rw [ba.right] at hb wb
  let b0:={b with pc:=0}
  have bb : Book g b0 := ba.transfer hb.indices
  obtain ⟨tc,c,hc,wcc,wcr⟩:=table_ones b0 rfl bb
  let c0:={c with pc:=0}
  have bc : Book g c0 := bb.transfer hc.indices
  obtain ⟨td,d,hd,wd⟩:=table_negative c0 rfl bc live
  let d0:={d with pc:=0}
  have bd : Book g d0 := bc.transfer hd.indices
  obtain ⟨te,e,he,we⟩:=table_identity d0 rfl bd
  have p1 : Prefix g.front s a:=fun x hx=>ha.memory x (Or.inl hx)
  have p2 : Prefix g.right a b:=fun x hx=>hb.memory x (Or.inl hx)
  have p3 : Prefix g.ones b c:=fun x hx=>hc.memory x (Or.inl hx)
  have p4 : Prefix g.negative c d:=fun x hx=>hd.memory x (Or.inl hx)
  have p5 : Prefix g.identity d e:=fun x hx=>he.memory x (Or.inl hx)
  obtain ⟨out,initialWords⟩:=table_meaning raw live p1 p2 p3 p4 p5 (by simpa using wa) (by simpa using wb) wcc wcr wd we
  let ticks:=ta+1+(tb+1+(tc+1+(td+1+(te+1+0))))
  have st : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution prepareSources s ticks e :=
    .cons _ _ s a e ta _ (st.symm ▸ ha.execution) ha.halted
      (.cons _ _ a b e tb _ hb.execution hb.halted (.cons _ _ b c e tc _ hc.execution hc.halted
        (.cons _ _ c d e td _ hd.execution hd.halted (.cons _ [] d e e te 0 he.execution he.halted (.nil e)))))
  have run:=NLARootChargedChainEndpoint.chain_executes prepareSources prepareSize (by simp [prepareSources])
    s e ticks pc trace
  let f:={e with pc:=prepareSize}
  have halt : Halted prepareProgram f := by
    have hs:=instruction_at_prefix (chainCode prepareSources 0 prepareSize) [] .halt
    rw [chainCode_length] at hs
    simpa only [Halted,prepareProgram,f,prepareSize,programSize] using hs
  have idx (i : ℕ) (hi : 128000 ≤ i) : f.indices i=s.indices i :=
    (he.indices i hi).trans ((hd.indices i hi).trans ((hc.indices i hi).trans ((hb.indices i hi).trans (ha.indices i hi))))
  refine ⟨ticks,f,run,halt,?_,⟨out.lambda,out.query,out.leftNodes,out.rightNodes,out.columnOnes,
    out.rowOnes,out.negative,out.generator,out.identity⟩,h.transfer idx,initialWords,idx,?_⟩
  · have ca:=ha.clock;have cb:=hb.clock;have cc:=hc.clock;have cd:=hd.clock;have ce:=he.clock
    dsimp only [ticks,prepareClock]
    omega
  · intro i hi
    exact (he.reals i hi).trans ((hd.reals i hi).trans ((hc.reals i hi).trans ((hb.reals i hi).trans (ha.reals i hi))))

end NLARootGeneralAuxiliaryLayout
end
