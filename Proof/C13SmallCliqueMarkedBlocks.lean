module
public meta import Lean.PrivateName
import all C13PathViaDisjointCycle
import all C13SixLightLargeBlock
import all C13SixDensePathShortcuts

/-! Christian Hissibini, private. With no long marked-to-marked route,
a sufficiently long rim leaves at most four marked vertices in its block. -/
namespace Erdos556External.C13SmallCliqueMarkedBlocks

open RamseyC9 C13ColourBlockFrontier
open C12ShortCircumference (relation edge_count)
open C12RostaFrame (Rim)
open C13PathsOnDisjointSets
open C13SixThirtyFastArithmetic (fastCap fastCap_exact)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def clique (a : Fin 3) : Nat := a.val+3
def base (a : Fin 3) : Nat := 6-a.val
def threshold (a : Fin 3) : Nat := base a+3
def charge (a : Fin 3) : Nat := a.val+1
def excess (a : Fin 3) (n : Nat) : Nat := if a=0 then n-25 else 0

def Free {n : Nat} (G : Graph n) (mark : Fin n→Prop) (a : Fin 3) : Prop :=
  ∀ k,threshold a≤k→∀ x y,mark x→mark y→¬Nonempty (G.SimplePath k x y)

noncomputable abbrev light := @C13CliqueSixWeightedBlocks.light

macro "smallCliqueCycleRim%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixWeightedBlocks
    `Erdos556External.C13CliqueSixWeightedBlocks.cycle_rim))
macro "smallCliqueLightCount%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixWeightedBlocks
    `Erdos556External.C13CliqueSixWeightedBlocks.light_count))
macro "smallCliqueMin%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixDensePathShortcuts
    `Erdos556External.C13SixDensePathShortcuts.minimum))
macro "smallCliqueSplit%" f:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BlockDecomposition f.getId))
macro "smallCliqueLightPull%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixWeightedBlocks
    `Erdos556External.C13CliqueSixWeightedBlocks.pull_light))

private theorem sparse_marks {n c : Nat} {G : Graph n} (a : Fin 3)
    (R : Rim (booleanView G) c) (long : 2*base a+1≤c)
    (mark : Fin n→Prop) (free : Free G mark a) (two : G.IsTwoConnected) :
    n≤(light mark).card+4 := by
  classical
  let B := (Finset.univ : Finset (Fin n)).filter mark
  let C := Finset.univ.map R.vertices
  let X := (Finset.univ : Finset (Fin c)).filter (fun i=>mark (R.vertices i))
  have triple : X.card≤3 := by
    have allowed {i j : Fin c} (hi : i∈X) (hj : j∈X) (before : i.val<j.val) :
        c-threshold a<j.val-i.val := by
      by_contra! h
      let l := c-(j.val-i.val)
      have edge : RamseyC9.cycleStep j l=i := Fin.ext (by
        change (j.val+(c-(j.val-i.val)))%c=i.val
        rw [show j.val+(c-(j.val-i.val))=i.val+c by have := j.isLt;omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt])
      have fits : l<c := by have := j.isLt;dsimp [l];omega
      obtain ⟨P⟩ := C13PathsOnDisjointSets.rim (booleanView G) R fits (Or.inr edge)
      have route : Nonempty (G.SimplePath l (R.vertices i) (R.vertices j)) := by
        exact (congrArg (fun J : Graph n=>Nonempty (J.SimplePath l (R.vertices i) (R.vertices j)))
          (relation_view G)) ▸ ⟨P.path⟩
      exact free l (by dsimp only [l];omega) _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 route
    by_contra! large
    obtain ⟨i,hi,afterI⟩ := (smallCliqueMin%) X (by omega)
    have eqI := Finset.card_erase_add_one hi
    obtain ⟨j,hj,afterJ⟩ := (smallCliqueMin%) (X.erase i) (by omega)
    have eqJ := Finset.card_erase_add_one hj
    obtain ⟨k,hk,afterK⟩ := (smallCliqueMin%) ((X.erase i).erase j) (by omega)
    have eqK := Finset.card_erase_add_one hk
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<(((X.erase i).erase j).erase k).card by omega)
    have jX := (Finset.mem_erase.mp hj).2
    have kX := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
    have preU := (Finset.mem_erase.mp hu).2
    have uX := (Finset.mem_erase.mp (Finset.mem_erase.mp preU).2).2
    have p := allowed hi jX (afterI j hj)
    have q := allowed jX kX (afterJ k hk)
    have r := allowed kX uX (afterK u hu)
    have room := u.isLt
    have aRoom := a.isLt
    unfold threshold base at *
    omega
  have map : X.map R.vertices=B∩C := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,
        Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    intro h
    obtain ⟨hb,hc⟩ := Finset.mem_inter.mp h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hc
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩,rfl⟩
  have on : (B∩C).card≤3 := by rw [←map,Finset.card_map];exact triple
  have off : (B\C).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra different
    have safe (i : Fin c) : R.vertices i≠x ∧ R.vertices i≠y := by
      have member : R.vertices i∈C := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact ⟨fun eq=>(Finset.mem_sdiff.mp hx).2 (eq ▸ member),
        fun eq=>(Finset.mem_sdiff.mp hy).2 (eq ▸ member)⟩
    have conn : (relation (booleanView G)).IsTwoConnected := by rw [relation_view];exact two
    obtain ⟨l,h,⟨P⟩⟩ := C13PathViaDisjointCycle.recruit (booleanView G) conn different R
      (by unfold base at long;have := a.isLt;omega)
      (minimum:=base a+1) (by omega) safe
    have longPath : Nonempty (G.SimplePath l x y) := by rw [←relation_view G];exact ⟨P⟩
    exact free l h x y (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2 longPath
  have count := (smallCliqueLightCount%) mark
  change (light mark).card+B.card=n at count
  have both := Finset.card_filter_add_card_filter_not (s:=B) (·∈C)
  rw [Finset.filter_mem_eq_inter,Finset.filter_notMem_eq_sdiff] at both
  omega

private def kopylovCap (m n : Nat) : Nat :=
  max (m.choose 2+m*(n-m)) ((2*m-1).choose 2+2*(n-2*m+1))

private theorem shortNumeric : ∀ a : Fin 3,∀ n : Fin 47,
    (if n.val<2*base a+1 then (RamseyC9.edgePairs n.val).length else kopylovCap (base a) n.val)
      ≤base a*(n.val-1) := by decide +kernel

private theorem longNumeric : ∀ a : Fin 3,∀ n : Fin 47,2*base a+1≤n.val →
    (if n.val≤17 then (if n.val=12 then 60 else fastCap n.val) else kopylovCap (base a+2) n.val)
      ≤base a*(n.val-1)+charge a*(n.val-5)+excess a n.val := by decide +kernel

private theorem local_bound {n : Nat} (G : Graph n) (a : Fin 3) (room : n≤46)
    (mark : Fin n→Prop) (free : Free G mark a) (two : G.IsTwoConnected)
    (short : ¬G.HasCycleAtLeast (2*base a+5)) (avoid : ¬(booleanView G).ContainsCycle 13)
    (noSeven : ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→G.Adj (f i) (f j)) :
    G.edgeCount≤base a*(n-1)+charge a*((light mark).card-1)+excess a n := by
  by_cases long : G.HasCycleAtLeast (2*base a+1)
  · obtain ⟨c,len,w,once,cycle⟩ := long
    obtain ⟨R,_⟩ := (smallCliqueCycleRim%) G w once cycle
    have card := Fintype.card_le_of_injective w once
    rw [Fintype.card_fin,Fintype.card_fin] at card
    have lights := sparse_marks a R len mark free two
    have full := longNumeric a ⟨n,by omega⟩ (len.trans card)
    change (if n≤17 then (if n=12 then 60 else fastCap n) else kopylovCap (base a+2) n)≤
      base a*(n-1)+charge a*(n-5)+excess a n at full
    have limit : G.edgeCount ≤ if n≤17 then (if n=12 then 60 else fastCap n) else kopylovCap (base a+2) n := by
      by_cases small : n≤17
      · rw [if_pos small]
        let F := booleanView G
        have eqGraph : relation F=G := relation_view _
        have eqEdges : F.edgeCount=G.edgeCount := by rw [←edge_count,eqGraph]
        rw [←eqEdges]
        have univPerm : (List.finRange n).Perm (Finset.univ : Finset (Fin n)).toList := by
          apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
          simp
        by_cases twelve : n=12
        · rw [if_pos twelve,←RamseyC12.Graph.edgeCountIn_finRange,F.edgeCountIn_perm univPerm]
          apply C13TwelveWithoutSeven.paid F Finset.univ (by simpa using twelve)
          rintro ⟨f,h⟩
          exact noSeven ⟨f,fun i j ij=>by
            have e : (relation F).Adj (f i) (f j) := h i j ij
            rwa [eqGraph] at e⟩
        rw [if_neg twelve]
        have e := C13CliqueSixRemainder.paid F (Finset.univ : Finset (Fin n)) (by simpa using (show n≤31 by omega)) avoid
        rw [←F.edgeCountIn_perm univPerm,RamseyC12.Graph.edgeCountIn_finRange,Finset.card_univ,Fintype.card_fin] at e
        have eq := fastCap_exact ⟨n,by omega⟩
        change C13CliqueSixRemainder.cap n=fastCap n at eq
        exact eq ▸ e
      rw [if_neg small]
      have lower : 2*(base a+2)+1≤n := by have := a.isLt;unfold base;omega
      have paid := KopylovOdd.kopylov_odd (m:=base a+2) G (by omega) lower two (by
        have eq : 2*(base a+2)+1=2*base a+5 := by omega
        rwa [eq])
      exact paid
    have adjust := Nat.mul_le_mul_left (charge a) (show n-5≤(light mark).card-1 by omega)
    omega
  have numeric := shortNumeric a ⟨n,by omega⟩
  change (if n<2*base a+1 then (RamseyC9.edgePairs n).length else kopylovCap (base a) n)≤base a*(n-1) at numeric
  have paid : G.edgeCount≤base a*(n-1) := by
    by_cases small : n<2*base a+1
    · rw [if_pos small] at numeric
      exact List.countP_le_length.trans numeric
    rw [if_neg small] at numeric
    have lower : 2*base a+1≤n := by omega
    have positive : 2≤base a := by have := a.isLt;unfold base;omega
    exact (KopylovOdd.kopylov_odd (m:=base a) G positive lower two long).trans numeric
  omega

#print axioms local_bound
end Erdos556External.C13SmallCliqueMarkedBlocks

