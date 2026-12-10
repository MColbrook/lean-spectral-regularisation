module

public import SpectralRegularisation.Implementation.SkinnyDenseRootWork
public import SpectralRegularisation.Implementation.RealWordSubtractRectWork

@[expose] public section

noncomputable section
namespace NLAStructuredSchurUpdateProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-! A width-preserving balanced Schur update, from ordinary stored K,B,C
and U1,U2,V1,V2. All original reads finish before either raw output is written.
The parent inverse controller will establish that its stored K is the actual
principal inverse; this subroutine itself has no inversion or rank oracle. -/

structure Data where
  n : ℕ
  w : ℕ
  k : ℕ
  b : ℕ
  c : ℕ
  u1 : ℕ
  u2 : ℕ
  v1 : ℕ
  v2 : ℕ
  outU : ℕ
  outV : ℕ

def words (d : Data) : ℕ := 2*d.n*d.w
def freshBase (d : Data) : ℕ := d.k+d.b+d.c+d.u1+d.u2+d.v1+d.v2+d.outU+d.outV+
  3*(2*d.n*d.n)+6*words d
def tempCL (d : Data) : ℕ := freshBase d+words d
def tempR (d : Data) : ℕ := tempCL d+words d
def tempRB (d : Data) : ℕ := tempR d+words d
def tempU (d : Data) : ℕ := tempRB d+words d
def tempV (d : Data) : ℕ := tempU d+words d
def temporaryEnd (d : Data) : ℕ := tempV d+words d

def allocationArguments : List Assignment := [
  .literal 1880 0,.literal 1881 2,
  .mul 1882 1850 1851,.mul 1882 1882 1881,
  .mul 1883 1850 1850,.mul 1883 1883 1881,
  .add 1870 1852 1853,.add 1870 1870 1854,.add 1870 1870 1855,
  .add 1870 1870 1856,.add 1870 1870 1857,.add 1870 1870 1858,
  .add 1870 1870 1859,.add 1870 1870 1860,
  .add 1870 1870 1883,.add 1870 1870 1883,.add 1870 1870 1883,
  .add 1870 1870 1882,.add 1870 1870 1882,.add 1870 1870 1882,
  .add 1870 1870 1882,.add 1870 1870 1882,.add 1870 1870 1882,
  .add 1871 1870 1882,.add 1872 1871 1882,.add 1873 1872 1882,
  .add 1874 1873 1882,.add 1875 1874 1882]

def leftArguments : List Assignment := [
  .add 1600 1850 1880,.add 1601 1851 1880,.add 1602 1852 1880,
  .add 1603 1855 1880,.add 1604 1870 1880]
def lowerLeftArguments : List Assignment := [
  .add 1600 1850 1880,.add 1601 1851 1880,.add 1602 1854 1880,
  .add 1603 1870 1880,.add 1604 1871 1880]
def rightArguments : List Assignment := [
  .add 1700 1850 1880,.add 1701 1851 1880,.add 1702 1852 1880,
  .add 1703 1857 1880,.add 1704 1872 1880]
def upperRightArguments : List Assignment := [
  .add 1700 1850 1880,.add 1701 1851 1880,.add 1702 1853 1880,
  .add 1703 1872 1880,.add 1704 1873 1880]
def leftSubtractArguments : List Assignment := [
  .add 0 1882 1880,.add 15 1856 1880,.add 16 1871 1880,.add 17 1874 1880]
def rightSubtractArguments : List Assignment := [
  .add 0 1882 1880,.add 15 1858 1880,.add 16 1873 1880,.add 17 1875 1880]
def leftOutputArguments : List Assignment := [
  .add 0 1882 1880,.add 15 1874 1880,.add 16 1859 1880]
def rightOutputArguments : List Assignment := [
  .add 0 1882 1880,.add 15 1875 1880,.add 16 1860 1880]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,
  program leftArguments,NLADenseSkinnyProgram.denseSkinnyProgram scheme,
  program lowerLeftArguments,NLADenseSkinnyProgram.denseSkinnyProgram scheme,
  program rightArguments,NLASkinnyDenseProgram.skinnyDenseProgram scheme,
  program upperRightArguments,NLASkinnyDenseProgram.skinnyDenseProgram scheme,
  program leftSubtractArguments,NLARealWordSubtract.subtractProgram,
  program rightSubtractArguments,NLARealWordSubtract.subtractProgram,
  program leftOutputArguments,copyWordsProgram,program rightOutputArguments,copyWordsProgram]

def updateProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def updateClock (q R : ℕ) (d : Data) : ℕ :=
  2*NLADenseSkinnyRoot.rootClock q R d.n d.w+2*NLASkinnyDenseProgram.rootClock q R d.n d.w+
    60*d.n*d.w+128

structure Inputs (d : Data) (s : MachineState) : Prop where
  n_eq : s.indices 1850 = d.n
  w_eq : s.indices 1851 = d.w
  k_eq : s.indices 1852 = d.k
  b_eq : s.indices 1853 = d.b
  c_eq : s.indices 1854 = d.c
  u1_eq : s.indices 1855 = d.u1
  u2_eq : s.indices 1856 = d.u2
  v1_eq : s.indices 1857 = d.v1
  v2_eq : s.indices 1858 = d.v2
  outU_eq : s.indices 1859 = d.outU
  outV_eq : s.indices 1860 = d.outV

structure Caches (d : Data) (s : MachineState) : Prop extends Inputs d s where
  fresh_eq : s.indices 1870 = freshBase d
  cl_eq : s.indices 1871 = tempCL d
  r_eq : s.indices 1872 = tempR d
  rb_eq : s.indices 1873 = tempRB d
  u_eq : s.indices 1874 = tempU d
  v_eq : s.indices 1875 = tempV d
  zero : s.indices 1880 = 0
  words_eq : s.indices 1882 = words d

end NLAStructuredSchurUpdateProgram
