module

public import SpectralRegularisation.Implementation.QuotientProductDFSChildTransferWork
public import SpectralRegularisation.Implementation.QuotientProductDFSDescentWork
public import SpectralRegularisation.Implementation.QuotientProductDFSRestoreWork
public import SpectralRegularisation.Implementation.QuotientProductDFSCounterRestoreWork

@[expose] public section

/-! Actual child call and reconstruction under the recursive induction
hypothesis. The complete DFS theorem discharges that hypothesis by decreasing h.
This helper alone does not establish a recursive multiplier. -/
noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSChildReturn
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductDFSCached NLAQuotientProductBFSShape
open NLAQuotientProductDFSInvariant NLAQuotientProductDFSMemory
open NLAQuotientProductDFSData NLAQuotientProductDFSChildEffects
open NLAQuotientProductDFSChildTransfer NLAQuotientProductDFSEffects

theorem child_return (hRoot arenaRoot aRoot bRoot h arena S q B : ℕ)
    (initial basis s : MachineState) (hp : s.pc=address 19)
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
    ∃ticks c,execute dfsProgram ticks s=some c ∧ c.pc=address 35 ∧
      RunInvariant h arena S initial basis q c ∧ c.indices 67000=1 ∧
      c.indices 67001=coefficientDim h ∧ c.indices 67002=arena+256*2^h ∧
      c.indices 67003=arena+20*2^h+2*q*coefficientDim h ∧
      (∀i,i<2*coefficientDim h → readComplex c.memory (arena+256*2^h) i=
        (NLAQuotientFFTCoefficientCodec.prefixPolynomial (coefficientDim h) (fun j =>
          readComplex basis.memory (arena+4*2^h) (q*coefficientDim h+j)) *
         NLAQuotientFFTCoefficientCodec.prefixPolynomial (coefficientDim h) (fun j =>
          readComplex basis.memory (arena+12*2^h) (q*coefficientDim h+j))).coeff i) ∧
      ticks ≤ B+NLAQuotientProductDFSRestore.restoreClock h S+3*q+27 := by
 obtain ⟨u,heu,hup,huh,hua,huS,hul,hur,hum,hure,hug,hui⟩ :=
  NLAQuotientProductDFSDescent.descend_execution hRoot arenaRoot aRoot bRoot
   h arena S q s hp hg hi.node hi.counter_eq
 have hgu:=globals_transfer hRoot arenaRoot aRoot bRoot s u hg hug
 obtain ⟨tv,v,hev,hvp,hv,htv⟩:=hChild u hup hgu huh hua huS hul hur
 have hgv:=globals_transfer hRoot arenaRoot aRoot bRoot u v hgu hv.globalFrame
 obtain ⟨w,hew,hwp,hwn,hwSource,hwf⟩ :=
  NLAQuotientProductDFSRestore.restore_parent hRoot arenaRoot aRoot bRoot
   h arena S v hvp hgv hv.node hS
 have hgw:=control_globals hRoot arenaRoot aRoot bRoot v w hgv hwf
 have hHeaderV : v.memory (arena+44*2^h)=(q:ℝ) := by
  calc
   _ = u.memory (arena+44*2^h) := child_prefix_frame h arena _ _ _ u v hv _ (by
     have hn : 0<2^h:=pow_pos (by decide) h
     omega)
   _ = (q:ℝ) := stored_header_value h arena q s u hum
 have hHeaderW : w.memory (arena+44*2^h)=(q:ℝ) := by
  rw [hwf.memory_eq]
  exact hHeaderV
 obtain ⟨c,hec,hcp,hcn,hcq,hcL,hcD,hcSource,hcOutput,hcf⟩ :=
  NLAQuotientProductDFSCounterRestore.restore_counter hRoot arenaRoot aRoot bRoot
   h arena S q (arena+256*2^h) w hwp hgw hwn hwSource hHeaderW
 have hcv : ControlFrame v c:=control_trans v w c hwf hcf
 have hcMem : c.memory=v.memory:=hcv.memory_eq
 have hLow : ∀x,x<arena+28*2^h → c.memory x=s.memory x := by
  intro x hx
  rw [hcMem]
  exact (child_prefix_frame h arena _ _ _ u v hv x (by omega)).trans
   (header_update_low h arena q s u hum x hx)
 have hOutside : ∀x,x<arena ∨ arena+512*2^h ≤ x → c.memory x=s.memory x := by
  intro x hx
  rw [hcMem]
  exact (child_parent_frame h arena _ _ _ hactive u v hv x hx).trans
   (header_update_outside h arena q s u hum x hx)
 have hGlobal : ∀i,73000 ≤ i → i<73100 → c.indices i=s.indices i :=
  fun i hil hir=>(hcv.globalFrame i hil hir).trans
   ((hv.globalFrame i hil hir).trans (hug i hil hir))
 have hHigh : ∀i,74000 ≤ i → c.indices i=s.indices i :=
  fun i hii=>(hcv.indexFrame i hii).trans ((hv.indexFrame i hii).trans (hui i hii))
 have hReal : ∀i,32 ≤ i → c.registers i=s.registers i := by
  intro i hii
  have huReal : u.registers i=s.registers i := by
   rw [hure]
   exact Function.update_of_ne (by omega : i≠0) _ _
  exact (hcv.realFrame i (by omega)).trans ((hv.realFrame i hii).trans huReal)
 have hic:=transfer_invariant h arena S q initial basis s c hi hcn hcq
  hLow hOutside hGlobal hHigh hReal
 have hPre : ∀x,x<arena+20*2^h → u.memory x=basis.memory x :=
  stored_header_prefix h arena S q initial basis s u hi hum
 have hProducts:=child_product_values h arena q (2*S+h%2) hq u v basis hv hPre
 have he1:=NLAScalarTrialSelector.execute_trans dfsProgram 12 tv s u v heu hev
 have he2:=NLAScalarTrialSelector.execute_trans dfsProgram (12+tv)
  (NLAQuotientProductDFSRestore.restoreClock h S) s v w he1 hew
 have he3:=NLAScalarTrialSelector.execute_trans dfsProgram
  (12+tv+NLAQuotientProductDFSRestore.restoreClock h S) (3*q+15) s w c he2 hec
 refine ⟨12+tv+NLAQuotientProductDFSRestore.restoreClock h S+(3*q+15),
  c,he3,hcp,hic,hcL,hcD,hcSource,hcOutput,?_,by omega⟩
 intro i hii
 rw [hcMem]
 exact hProducts i hii

end NLAQuotientProductDFSChildReturn
