module

public import SpectralRegularisation.Implementation.QuotientProductDFSChildReturnWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSChildBody
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductDFSCached NLAQuotientProductBFSShape
open NLAQuotientProductDFSInvariant NLAQuotientProductDFSData
open NLAQuotientProductDFSChildEffects NLAQuotientProductDFSChildTransfer
open NLAQuotientProductDFSEffects NLAQuotientProductDFSFold

theorem child_body (hRoot arenaRoot aRoot bRoot h arena S q B : ℕ)
    (initial basis s : MachineState) (hp : s.pc=address 18)
    (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hi : RunInvariant h arena S initial basis q s)
    (hactive : 6 ≤ h) (hS : 1 ≤ S) (hq : q<transformLength h)
    (hChild : ∀u : MachineState, u.pc=address 1 →
      Globals hRoot arenaRoot aRoot bRoot u →
      u.indices 73100=nextExponent h → u.indices 73102=arena+256*2^h →
      u.indices 73103=2*S+h%2 →
      u.indices 73104=arena+4*2^h+2*q*coefficientDim h →
      u.indices 73105=arena+12*2^h+2*q*coefficientDim h →
      ∃ticks v,execute dfsProgram ticks u=some v ∧ v.pc=address 25 ∧
        NodeResult (nextExponent h) (arena+256*2^h)
          (arena+4*2^h+2*q*coefficientDim h)
          (arena+12*2^h+2*q*coefficientDim h) (2*S+h%2) u v ∧ ticks ≤ B) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ final.pc=address 18 ∧
      RunInvariant h arena S initial basis (q+1) final ∧
      ticks ≤ B+NLAQuotientProductDFSRestore.restoreClock h S+3*q+18*coefficientDim h+71 := by
 let start : MachineState:={s with pc:=address 19}
 have heGuard:=branch_execution 18 73106 73109 (address 19) (address 21)
  (by decide) rfl s hp
 have hsGuard : execute dfsProgram 1 s=some start := by
  simpa only [hi.counter_eq,hi.node.shape.length_eq,if_pos hq] using heGuard
 have hiStart : RunInvariant h arena S initial basis q start:=
  invariant_pc h arena S q (address 19) initial basis s hi
 have hgStart : Globals hRoot arenaRoot aRoot bRoot start:=
  globals_transfer hRoot arenaRoot aRoot bRoot s start hg (fun _ _ _=>rfl)
 obtain ⟨tc,c,hec,hcp,hic,hcL,hcD,hcSource,hcOutput,hProducts,hcTime⟩ :=
  NLAQuotientProductDFSChildReturn.child_return hRoot arenaRoot aRoot bRoot
   h arena S q B initial basis start rfl hgStart hiStart hactive hS hq hChild
 have hgc : Globals hRoot arenaRoot aRoot bRoot c :=
  globals_transfer hRoot arenaRoot aRoot bRoot s c hg
   (fun i hil hir=>(hic.globalFrame i hil hir).trans (hi.globalFrame i hil hir).symm)
 obtain ⟨tf,f,hef,hfp,hfn,hfq,hFold,hfTime⟩ :=
  fold_child h arena S q c hcp hic.node hq hic.counter_eq hcL hcD hcSource hcOutput
 have hgf : Globals hRoot arenaRoot aRoot bRoot f :=
  globals_transfer hRoot arenaRoot aRoot bRoot c f hgc
   (fun i hil _=>hFold.indexFrame i (by omega))
 let final : MachineState:=
  {f with
    pc := address 18
    indices := Function.update f.indices 73106 (f.indices 73106+f.indices 73091)}
 have heBump:=increment_execution 36 73106 73106 73091 (address 18) (by decide) rfl f hfp
 have hFinalNode : NodeData h arena S final := bump_node h arena S f (address 18) hfn
 have hCounter : final.indices 73106=q+1 := by
  simp [final,hfq,hgf.one_eq]
 have hnew := folded_child_class h arena q (arena+256*2^h) c f hFold
  (fun j=>readComplex basis.memory (arena+4*2^h) (q*coefficientDim h+j))
  (fun j=>readComplex basis.memory (arena+12*2^h) (q*coefficientDim h+j)) hProducts
 have hClass : NLAQuotientFFTInvariant.coefficientClasses (coefficientDim h)
      (arena+20*2^h) final.memory q=rowProduct h arena basis.memory q := hnew
 have hGlobal : ∀i,73000 ≤ i → i<73100 → final.indices i=c.indices i := by
  intro i hil hir
  have heq : final.indices i=f.indices i := by
   simp [final,show i≠73106 by omega]
  exact heq.trans (hFold.indexFrame i (by omega))
 have hHigh : ∀i,74000 ≤ i → final.indices i=c.indices i := by
  intro i hii
  have heq : final.indices i=f.indices i := by
   simp [final,show i≠73106 by omega]
  exact heq.trans (hFold.indexFrame i (by omega))
 have hReal : ∀i,32 ≤ i → final.registers i=c.registers i :=
  fun i hii=>hFold.realFrame i (by omega)
 have hInvariant := extend_invariant h arena S q initial basis c final hic hq
  hFinalNode hCounter hClass hFold.memoryFrame hGlobal hHigh hReal
 have he1:=NLAScalarTrialSelector.execute_trans dfsProgram 1 tc s start c hsGuard hec
 have he2:=NLAScalarTrialSelector.execute_trans dfsProgram (1+tc) tf s c f he1 hef
 have he3:=NLAScalarTrialSelector.execute_trans dfsProgram (1+tc+tf) 1 s f final he2 heBump
 exact ⟨1+tc+tf+1,final,he3,rfl,hInvariant,by omega⟩

end NLAQuotientProductDFSChildBody
