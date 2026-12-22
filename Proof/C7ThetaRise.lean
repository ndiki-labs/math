module
import all C7ThetaRules
import all C7ThetaPlan
namespace Erdos556External.C7ThetaRise
open C7ThetaTrace C7ThetaCount C7ThetaProof C7ThetaPlan C7ThetaRules
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
open scoped Classical
variable {n δ : Nat} {G : Graph n} (bd : Floor G δ)
include bd

theorem done4 : Avoid G 9 713624526918363157471206387161790312374075430 := by
  intro v inj good
  have board : Board G v δ 1 := ⟨bd.minimum,inj,fun _ _ h s=>contradiction bd.absent h s,
    by decide,bd.stock,bd.small,by have:=bd.stock;have:=bd.small;omega⟩
  apply X14_0.deny board good
  intro i j _ _ bad
  simp [arc] at bad

theorem done3 : Avoid G 9 356812603742521887595323595088198135960567862 := by
  intro v inj good
  have board : Board G v δ 1 := ⟨bd.minimum,inj,fun _ _ h s=>contradiction bd.absent h s,
    by decide,bd.stock,bd.small,by have:=bd.stock;have:=bd.small;omega⟩
  apply X13_0.deny board good
  intro i j _ _ bad
  simp [arc] at bad

theorem tips4 : Avoid G 9 44604212658592941721541149909086302282973222 := by
  exact sub (done4 bd) 7911501826080 (by decide +kernel)

theorem pair4 : Avoid G 8 2722261531695438469713363789579203903526 := by
  refine grow bd 1 (by decide) (by decide) (by decide +kernel) (tips4 bd)
    {0,2,3,4,5} (by decide) ?_
  intro j miss diff
  fin_cases j
  · exact (miss (by decide)).elim
  · exact (diff rfl).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact direct bd 2187432096 (by decide +kernel)
  · exact direct bd 1313999936 (by decide +kernel)

theorem rotate4 : Avoid G 9 89203065877695082551588436919746415778070702 := by
  exact sub (pair4 bd) 282462262403 (by decide +kernel)

theorem second4 : Avoid G 8 85083572589985445563829135377568104622 := by
  refine grow bd 2 (by decide) (by decide) (by decide +kernel) (rotate4 bd)
    {0,1,3,5,7} (by decide) ?_
  intro j miss diff
  fin_cases j
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (diff rfl).elim
  · exact (miss (by decide)).elim
  · exact direct bd 1247907904 (by decide +kernel)
  · exact (miss (by decide)).elim
  · exact direct bd 1245812800 (by decide +kernel)
  · exact (miss (by decide)).elim

theorem first4 : Avoid G 7 12980859750829697985483519626051630 := by
  refine grow bd 0 (by decide) (by decide) (by decide +kernel) (second4 bd)
    {1,2,3,5,6} (by decide) ?_
  intro j miss diff
  fin_cases j
  · exact (diff rfl).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact direct bd 1146293376 (by decide +kernel)
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim

theorem other4 : Avoid G 8 680577714701627756626986498196845625382 := by
  exact sub (pair4 bd) 213846689824 (by decide +kernel)

theorem half4 : Avoid G 7 12980859750829697931440324095508518 := by
  exact force bd 3 (by decide) (by decide +kernel) (other4 bd) 12980859750829697985483519626051630 (by decide +kernel) (first4 bd)

theorem open4 : Avoid G 7 2596169474436977838254937970311206 := by
  exact force bd 5 (by decide) (by decide +kernel) (pair4 bd) 12980859750829697931440324095508518 (by decide +kernel) (half4 bd)

theorem noFour : Avoid G 6 21045169562871068185198854182 := by
  refine grow bd 3 (by decide) (by decide) (by decide +kernel) (open4 bd)
    {0,1,2,4,5} (by decide) ?_
  intro j miss diff
  fin_cases j
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (diff rfl).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim

theorem part3_8 : Avoid G 8 680566031917329543176906209722690175030 := by
  refine grow bd 4 (by decide) (by decide) (by decide +kernel) (done3 bd)
    {0,1,2,3,6} (by decide) ?_
  intro j miss diff
  fin_cases j
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (diff rfl).elim
  · exact sub (noFour bd) 172066848 (by decide +kernel)
  · exact (miss (by decide)).elim
  · exact sub (noFour bd) 141658144 (by decide +kernel)

theorem part3_7 : Avoid G 7 1298075452616247851151849940058166 := by
  refine grow bd 3 (by decide) (by decide) (by decide +kernel) (part3_8 bd)
    {0,1,2,4,5} (by decide) ?_
  intro j miss diff
  fin_cases j
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (diff rfl).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact sub (noFour bd) 137562144 (by decide +kernel)

theorem part3_6 : Avoid G 6 1237982540944014827811242038 := by
  refine grow bd 2 (by decide) (by decide) (by decide +kernel) (part3_7 bd)
    {0,1,3,4,5} (by decide) ?_
  intro j miss diff
  fin_cases j
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (diff rfl).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim

theorem noThree : Avoid G 5 42501658634552912117782 := by
  refine grow bd 0 (by decide) (by decide) (by decide +kernel) (part3_6 bd)
    {1,2,3,4} (by decide) ?_
  intro j miss diff
  fin_cases j
  · exact (diff rfl).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim


#print axioms noFour
#print axioms noThree
end Erdos556External.C7ThetaRise
