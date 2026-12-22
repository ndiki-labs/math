module
import all Even21SixFanSearch7
import all Even21StrongFanExecute
import all Odd34FanWitness
import all Even21FanPaired

namespace Erdos556External.Even21StrongSixFanMechanics
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Even21SixFan7
set_option autoImplicit false
universe u

def LocalSelection : Prop :=
  ∀ (h : Nat) (loss : Finset (Edge 6)) (pair : Fin 3)
    (b c : Option (Option (Core 6))) (front : h=0 ∨ h=1)
    (legal : ∀ e∈loss,e∈available h) (small : loss.card≤8)
    (bound : localBound ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩),
    let S : Shape 6 := ⟨h,loss,(ends h pair).1,(ends h pair).2,b,c⟩
    Outcome (Odd29FanData.Bounds.fromShape S)

private theorem exclude_front {V : Type u} [Fintype V] {p δ h : Nat} (selection : LocalSelection) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ) (stock : 32≤δ) (long : 14≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) (room : h+3≤6) (front : h=0 ∨ h=1)
    (b c : Exterior P Q apart) (different : b≠c) (i j : Core 6)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val)
    (heavy : 10<contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)) : False := by
  classical
  have ne : i≠j := fun eq=>by have near:=gap.2.1;rw [eq] at near;omega
  obtain ⟨a,canA,countA,linksA,fullB⟩ := Odd34FanWitness.six G P Q apart detour b i j ne bi bj
  obtain ⟨d,canD,countD,linksD,fullC⟩ := Odd34FanWitness.six G P Q apart detour c i j ne ci cj
  let M := missing G Q h
  have ceiling := coreBudget G Q h room
  change M.card+_+_≤2*6 at ceiling
  have admissible : ∀ e∈M,e∈available h := by
    intro e mem
    exact in_available h e ((Finset.mem_filter.mp mem).2.1)
  have count_le (tag : Option (Option (Core 6))) : count tag≤4 := by
    cases tag with
    | none => decide
    | some extra => cases extra <;> decide +revert
  have maxB := count_le a
  have maxC := count_le d
  have slots : ((available (q:=6) h).toFinset).card=8 := by
    rcases front with rfl|rfl <;> decide +kernel
  have cardM := Finset.card_le_card (show M⊆(available (q:=6) h).toFinset from
    fun e mem=>List.mem_toFinset.mpr (admissible e mem))
  have few : M.card≤8 := by omega
  obtain ⟨pair,first,last⟩ := Odd35LowWitness.classify_ends room i j gap
  change (ends h pair).1=i at first
  change (ends h pair).2=j at last
  let S : Shape 6 := ⟨h,M,(ends h pair).1,(ends h pair).2,a,d⟩
  have guard : localBound S := by
    change (h=0 ∨ h=1) ∧ 10+M.card < 12+count a+count d ∧
      noCollision (ends h pair).1 (ends h pair).2 a=true ∧
      noCollision (ends h pair).1 (ends h pair).2 d=true ∧ Odd33SixFanCertificate.oddGuard S
    rw [first,last]
    refine ⟨by omega,?_,canA,canD,?_⟩
    · omega
    intro full e listed hinge
    have misses := full.elim (fun full=>Odd34FanWitness.noOddChords G P Q apart detour b (fullB full))
      (fun full=>Odd34FanWitness.noOddChords G P Q apart detour c (fullC full))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hinge,?_⟩
    rcases listed with rfl|rfl|rfl
    · exact misses.1
    · exact misses.2.1
    exact misses.2.2
  have result := selection h M pair a d front admissible few guard
  have bPhysical (k : Core 6) : back S.b S.i S.j k=true ↔ G.Adj (Q.vertex k) b.val.val := by
    change back a (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksA k
  have cPhysical (k : Core 6) : back S.c S.i S.j k=true ↔ G.Adj (Q.vertex k) c.val.val := by
    change back d (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksD k
  let bounds := Odd29FanData.Bounds.fromShape S
  have known := known_real b c S rfl bPhysical cPhysical
  have upper := upper_real b c S rfl bPhysical cPhysical
  rcases result with direct|⟨W,cover⟩|⟨W,x,y,paired,sharp⟩
  · exact Even21StrongFanExecute.exclude G minimum margin stock long (by decide) P Q apart standard detour
      b c different S rfl bPhysical cPhysical (Or.inl direct)
  · have packed : Odd31FanData.Valid S W := by
      obtain ⟨rows,subset,walk,share,blocked,price⟩ := cover
      refine ⟨rows,subset,walk,share,blocked,?_⟩
      rcases price with five|⟨count,cost⟩
      · exact Or.inl five
      exact Or.inr ⟨count,cost.trans (by decide)⟩
    exact Even21StrongFanExecute.exclude G minimum margin stock long (by decide) P Q apart standard detour
      b c different S rfl bPhysical cPhysical (Or.inr ⟨W,packed⟩)
  exact Even21FanPaired.exclude G minimum (by omega) P Q apart standard detour b c different
    bounds known upper W x y paired (by simpa using sharp)

theorem exclude {V : Type u} [Fintype V] {p δ h : Nat} (selection : LocalSelection) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ) (stock : 32≤δ) (long : 14≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) (room : h+3≤6)
    (b c : Exterior P Q apart) (different : b≠c) (i j : Fin 7)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val)
    (heavy : 10<contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)) : False := by
  by_cases front : h=0 ∨ h=1
  · exact exclude_front selection G minimum margin stock long P Q apart standard detour room front b c
      different i j gap bi bj ci cj heavy
  let m := 3-h
  have mirroredRoom : m+3≤6 := by dsimp [m]; omega
  have mirroredFront : m=0 ∨ m=1 := by dsimp [m]; omega
  let symm : ∀ x y,G.Adj x y→G.Adj y x := fun _ _ hh=>hh.symm
  let reverse (k : Fin 7) : Fin 7 := ⟨6-k.val,by omega⟩
  let R : Path G.Adj 7 := PathExtension.reversed symm Q
  have apartR (u : Fin (p+1)) (k : Fin 7) : P.vertex u≠R.vertex k := apart u (reverse k)
  let bR : Exterior P R apartR := ⟨b.val,fun k=>b.property (reverse k)⟩
  let cR : Exterior P R apartR := ⟨c.val,fun k=>c.property (reverse k)⟩
  have distinct : bR≠cR := by
    intro eq
    apply different
    apply Subtype.ext
    have same := congrArg Subtype.val eq
    exact same
  have sameOne : R.vertex (⟨m+1,by omega⟩ : Fin 7)=Q.vertex ⟨h+2,by omega⟩ := by
    change Q.vertex ⟨6-(m+1),_⟩=Q.vertex ⟨h+2,_⟩
    congr 1
    apply Fin.ext
    dsimp [m]
    omega
  have sameTwo : R.vertex (⟨m+2,by omega⟩ : Fin 7)=Q.vertex ⟨h+1,by omega⟩ := by
    change Q.vertex ⟨6-(m+2),_⟩=Q.vertex ⟨h+1,_⟩
    congr 1
    apply Fin.ext
    dsimp [m]
    omega
  have pay : 10<contacts R bR.val.val+contacts R cR.val.val+
      contacts R (R.vertex ⟨m+1,by omega⟩)+contacts R (R.vertex ⟨m+2,by omega⟩) := by
    rw [sameOne,sameTwo]
    dsimp only [R,bR,cR]
    simp only [PathExtension.contacts_reversed]
    omega
  have restored (k : Fin 7) : R.vertex (reverse k)=Q.vertex k := by
    change Q.vertex (reverse (reverse k))=Q.vertex k
    congr 1
    apply Fin.ext
    change 6-(6-k.val)=k.val
    omega
  have rGap : m ≤ (reverse j).val ∧ (reverse j).val+1 < (reverse i).val ∧ (reverse i).val≤m+3 := by
    obtain ⟨low,far,high⟩ := gap
    dsimp [reverse,m]
    omega
  have none : ¬OutsideExtension P R := by
    rintro ⟨d,lo,hi,W,start,finish,away⟩
    apply detour
    refine ⟨d,lo,hi,PathExtension.reversed symm W,?_,?_,?_⟩
    · have index : (⟨6+d-0,by omega⟩ : Fin (6+d+1))=⟨6+d,by omega⟩ :=
        Fin.ext (Nat.sub_zero _)
      change W.vertex ⟨6+d-0,by omega⟩=Q.vertex 0
      rw [index]
      exact finish.trans (show R.vertex ⟨6,by decide⟩=Q.vertex 0 from rfl)
    · have index : (⟨6+d-(6+d),by omega⟩ : Fin (6+d+1))=⟨0,by omega⟩ :=
        Fin.ext (Nat.sub_self _)
      change W.vertex ⟨6+d-(6+d),by omega⟩=Q.vertex 6
      rw [index]
      exact start.trans (show R.vertex ⟨0,by decide⟩=Q.vertex 6 from rfl)
    intro u k
    exact away u ⟨6+d-k.val,by omega⟩
  exact exclude_front selection G minimum margin stock long P R apartR standard none (h:=m)
    mirroredRoom mirroredFront bR cR distinct (reverse j) (reverse i) rGap
    ((restored j).symm ▸ bj) ((restored i).symm ▸ bi)
    ((restored j).symm ▸ cj) ((restored i).symm ▸ ci) pay

#print axioms exclude
end Erdos556External.Even21StrongSixFanMechanics
