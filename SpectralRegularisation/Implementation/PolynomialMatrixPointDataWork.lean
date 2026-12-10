module

public import SpectralRegularisation.Implementation.PolynomialMatrixPointLayoutWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixPointData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialMatrixPointProgram NLAPolynomialMatrixPointLayout

structure Cached (k m a b output t : ℕ) (s : MachineState) : Prop where
  order : s.indices 9500=k
  points : s.indices 9501=m
  temporaryA : s.indices 9505=NLAPolynomialMatrixPointLayout.temporaryA output k m
  temporaryB : s.indices 9506=NLAPolynomialMatrixPointLayout.temporaryB output k m
  counter : s.indices 9507=t
  leftCursor : s.indices 9508=a+2*t
  rightCursor : s.indices 9509=b+2*t
  outputCursor : s.indices 9510=pointBase output k t
  cells : s.indices 9511=k*k
  one : s.indices 9512=1
  two : s.indices 9513=2
  zero : s.indices 9514=0
  outputStride : s.indices 9515=2*(k*k)

theorem setup_safe : NLANaturalIndexSSA.Safe setupAssignments := by decide

theorem setup_cached (k m a b output : ℕ) (s : MachineState)
    (hk : s.indices 0=k) (hm : s.indices 1=m) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (houtput : s.indices 17=output) :
    Cached k m a b output 0 (run setupAssignments s) := by
  let t := run setupAssignments s
  have eqn := NLANaturalIndexSSA.run_equations setupAssignments setup_safe s
  have addEq (d l r : ℕ) (h : Assignment.add d l r ∈ setupAssignments) :
      t.indices d=t.indices l+t.indices r := eqn (.add d l r) h
  have mulEq (d l r : ℕ) (h : Assignment.mul d l r ∈ setupAssignments) :
      t.indices d=t.indices l*t.indices r := eqn (.mul d l r) h
  have keep (i : ℕ) (hi : i<9500) : t.indices i=s.indices i := by
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega
  have hzero : t.indices 9514=0 := eqn (.literal 9514 0) (by simp [setupAssignments])
  have hone : t.indices 9512=1 := eqn (.literal 9512 1) (by simp [setupAssignments])
  have htwo : t.indices 9513=2 := eqn (.literal 9513 2) (by simp [setupAssignments])
  have hk' : t.indices 9500=k := by
    simpa only [keep 0 (by omega),hk,hzero,Nat.add_zero] using addEq 9500 0 9514 (by simp [setupAssignments])
  have hm' : t.indices 9501=m := by
    simpa only [keep 1 (by omega),hm,hzero,Nat.add_zero] using addEq 9501 1 9514 (by simp [setupAssignments])
  have ha' : t.indices 9502=a := by
    simpa only [keep 15 (by omega),ha,hzero,Nat.add_zero] using addEq 9502 15 9514 (by simp [setupAssignments])
  have hb' : t.indices 9503=b := by
    simpa only [keep 16 (by omega),hb,hzero,Nat.add_zero] using addEq 9503 16 9514 (by simp [setupAssignments])
  have ho' : t.indices 9504=output := by
    simpa only [keep 17 (by omega),houtput,hzero,Nat.add_zero] using addEq 9504 17 9514 (by simp [setupAssignments])
  have hcells : t.indices 9511=k*k := by
    simpa only [hk'] using mulEq 9511 9500 9500 (by simp [setupAssignments])
  have hstride : t.indices 9515=2*(k*k) := by
    simpa only [htwo,hcells] using mulEq 9515 9513 9511 (by simp [setupAssignments])
  have htotal : t.indices 9516=2*(k*k)*m := by
    simpa only [hstride,hm'] using mulEq 9516 9515 9501 (by simp [setupAssignments])
  have hgap : t.indices 9517=2*m := by
    simpa only [htwo,hm'] using mulEq 9517 9513 9501 (by simp [setupAssignments])
  have hend : t.indices 9518=output+2*(k*k)*m := by
    simpa only [ho',htotal] using addEq 9518 9504 9516 (by simp [setupAssignments])
  have hA : t.indices 9505=NLAPolynomialMatrixPointLayout.temporaryA output k m := by
    simpa only [hend,hgap,NLAPolynomialMatrixPointLayout.temporaryA,valuesEnd] using
      addEq 9505 9518 9517 (by simp [setupAssignments])
  have hB : t.indices 9506=NLAPolynomialMatrixPointLayout.temporaryB output k m := by
    simpa only [hA,hstride,NLAPolynomialMatrixPointLayout.temporaryB] using
      addEq 9506 9505 9515 (by simp [setupAssignments])
  refine ⟨hk',hm',hA,hB,?_,?_,?_,?_,hcells,hone,htwo,hzero,hstride⟩
  · exact eqn (.literal 9507 0) (by simp [setupAssignments])
  · simpa only [ha',hzero,Nat.add_zero,Nat.mul_zero] using
      addEq 9508 9502 9514 (by simp [setupAssignments])
  · simpa only [hb',hzero,Nat.add_zero,Nat.mul_zero] using
      addEq 9509 9503 9514 (by simp [setupAssignments])
  · simpa only [ho',hzero,Nat.add_zero,pointBase,Nat.mul_zero] using
      addEq 9510 9504 9514 (by simp [setupAssignments])

theorem cached_transfer (k m a b output t : ℕ) (s u : MachineState)
    (hc : Cached k m a b output t s)
    (hi : ∀ i, 9500 ≤ i → u.indices i=s.indices i) : Cached k m a b output t u := by
  rcases hc with ⟨hk,hm,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩
  constructor <;> first | exact (hi _ (by omega)).trans (by assumption)

theorem setup_execute_cached {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (k m a b output : ℕ) (s : MachineState) (hpc : s.pc=address scheme 0)
    (hk : s.indices 0=k) (hm : s.indices 1=m) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (houtput : s.indices 17=output) :
    ∃ u, execute (pointProgram scheme) 20 s=some u ∧ u.pc=address scheme 1 ∧
      Cached k m a b output 0 u ∧ u.memory=s.memory ∧ u.registers=s.registers ∧
      (∀ i, 9540 ≤ i → u.indices i=s.indices i) := by
  let source : MachineState := {s with pc:=0}
  let t := run setupAssignments source
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments source rfl
  have hExec := execute_call scheme 0 1 (NLANaturalIndexCode.program setupAssignments)
    (by decide) rfl s t hpc setupAssignments.length he hh
  refine ⟨callResult scheme 1 t,by simpa [setupAssignments] using hExec,rfl,?_,?_,?_,?_⟩
  · rcases setup_cached k m a b output source hk hm ha hb houtput with
      ⟨hk,hm,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩
    exact ⟨hk,hm,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩
  · exact run_memory setupAssignments source
  · exact run_reals setupAssignments source
  · intro i hi
    change (run setupAssignments source).indices i=s.indices i
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega

end NLAPolynomialMatrixPointData
