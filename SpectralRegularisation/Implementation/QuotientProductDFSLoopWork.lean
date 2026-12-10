module

public import SpectralRegularisation.Implementation.QuotientProductDFSChildBodyWork
public import SpectralRegularisation.Implementation.RootQuotientWordCostWork

@[expose] public section

/-! Counted finite child loop under the recursive induction hypothesis.
The whole-node theorem discharges that hypothesis by strict height descent. -/
noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSLoop
open scoped BigOperators
open DeterministicSpectralRegularisation
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductDFSCached NLAQuotientProductBFSShape
open NLAQuotientProductDFSInvariant NLAQuotientProductDFSData

def loopClock (h S B q : ℕ) : ℕ :=
 q*(B+NLAQuotientProductDFSRestore.restoreClock h S+18*coefficientDim h+71)+
  (Finset.range q).sum (fun i : ℕ => (3*i : ℕ))

theorem loopClock_step (h S B q : ℕ) :
    loopClock h S B (q+1)=loopClock h S B q+
      (B+NLAQuotientProductDFSRestore.restoreClock h S+3*q+18*coefficientDim h+71) := by
 unfold loopClock
 rw [Finset.sum_range_succ]
 ring

theorem loop_prefix (hRoot arenaRoot aRoot bRoot h arena S B count : ℕ)
    (initial basis s : MachineState) (hp : s.pc=address 18)
    (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hi : RunInvariant h arena S initial basis 0 s)
    (hactive : 6 ≤ h) (hS : 1 ≤ S) (hcount : count ≤ transformLength h)
    (hChild : ∀q,q<transformLength h → ∀u : MachineState, u.pc=address 1 →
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
      RunInvariant h arena S initial basis count final ∧ ticks ≤ loopClock h S B count := by
 induction count with
 | zero =>
   exact ⟨0,s,rfl,hp,hi,by simp [loopClock]⟩
 | succ q ih =>
   obtain ⟨t,v,he,hvp,hv,ht⟩:=ih (by omega)
   have hq : q<transformLength h:=by omega
   have hgv : Globals hRoot arenaRoot aRoot bRoot v :=
    globals_transfer hRoot arenaRoot aRoot bRoot s v hg
      (fun i hil hir=>(hv.globalFrame i hil hir).trans (hi.globalFrame i hil hir).symm)
   obtain ⟨u,f,hef,hfp,hf,hu⟩ :=
    NLAQuotientProductDFSChildBody.child_body hRoot arenaRoot aRoot bRoot
     h arena S q B initial basis v hvp hgv hv hactive hS hq (hChild q hq)
   have heFinal:=NLAScalarTrialSelector.execute_trans dfsProgram t u s v f he hef
   refine ⟨t+u,f,heFinal,hfp,hf,?_⟩
   rw [loopClock_step]
   exact Nat.add_le_add ht hu

theorem loop_execution (hRoot arenaRoot aRoot bRoot h arena S B : ℕ)
    (initial basis s : MachineState) (hp : s.pc=address 18)
    (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hi : RunInvariant h arena S initial basis 0 s)
    (hactive : 6 ≤ h) (hS : 1 ≤ S)
    (hChild : ∀q,q<transformLength h → ∀u : MachineState, u.pc=address 1 →
      Globals hRoot arenaRoot aRoot bRoot u →
      u.indices 73100=nextExponent h → u.indices 73102=arena+256*2^h →
      u.indices 73103=2*S+h%2 →
      u.indices 73104=arena+4*2^h+2*q*coefficientDim h →
      u.indices 73105=arena+12*2^h+2*q*coefficientDim h →
      ∃ticks v,execute dfsProgram ticks u=some v ∧ v.pc=address 25 ∧
        NodeResult (nextExponent h) (arena+256*2^h)
          (arena+4*2^h+2*q*coefficientDim h)
          (arena+12*2^h+2*q*coefficientDim h) (2*S+h%2) u v ∧ ticks ≤ B) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ final.pc=address 21 ∧
      RunInvariant h arena S initial basis (transformLength h) final ∧
      ticks ≤ loopClock h S B (transformLength h)+1 := by
 obtain ⟨t,v,he,hvp,hv,ht⟩:=loop_prefix hRoot arenaRoot aRoot bRoot
  h arena S B (transformLength h) initial basis s hp hg hi hactive hS le_rfl hChild
 let final : MachineState:={v with pc:=address 21}
 have hguard:=branch_execution 18 73106 73109 (address 19) (address 21)
  (by decide) rfl v hvp
 have hExit : execute dfsProgram 1 v=some final := by
  simpa only [hv.counter_eq,hv.node.shape.length_eq,lt_self_iff_false,ite_false] using hguard
 exact ⟨t+1,final,NLAScalarTrialSelector.execute_trans dfsProgram t 1 s v final he hExit,
  rfl,NLAQuotientProductDFSChildTransfer.invariant_pc h arena S (transformLength h)
   (address 21) initial basis v hv,by omega⟩

theorem loopClock_bound (h S B : ℕ) :
    loopClock h S B (transformLength h) ≤
      (transformLength h)*(B+NLAQuotientProductDFSRestore.restoreClock h S+
        18*coefficientDim h+71)+16*2^h := by
 have hsum : (Finset.range (transformLength h)).sum (fun i : ℕ => (3*i : ℕ)) ≤
     16*2^h := by
  calc
   _ ≤ (Finset.range (transformLength h)).sum (fun i : ℕ => (3*i+4 : ℕ)) :=
    Finset.sum_le_sum (fun _ _=>by omega)
   _ ≤ _ := NLARootQuotientTraversalCost.parent_ordinal_cost h
 exact Nat.add_le_add_left hsum _

end NLAQuotientProductDFSLoop
