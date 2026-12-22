module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r202 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,3),31694603136⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,4),1980904528,0,2⟩],[]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready202 : r202.valid (C28ChordBounds.chord 10141282173668590862370943008802)=true :=
  C28LongCover.complete r202 (C28ChordBounds.chord 10141282173668590862370943008802) (by decide +kernel) (C28LongCover.check_sound r202 (by decide +kernel))
theorem value202 : Target.{u} 7 10141282173668590862370943008802 10141436918534693783608110612710 :=
  C28LongNumeric.leaf r202 (by decide) (by decide) ready202 (by decide +kernel) (by decide +kernel)
private def r203 : Rule 7 := ⟨1,1916032528,5,344865,1,5,[⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(4,6),1985229328,4,6⟩],[⟨(1,3),(4,6),2,509294557200⟩]⟩,⟨[⟨(1,5),1916032528,1,3⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready203 : r203.valid (C28ChordBounds.chord 10141282173668590862920698822658)=true :=
  C28LongCover.complete r203 (C28ChordBounds.chord 10141282173668590862920698822658) (by decide +kernel) (C28LongCover.check_sound r203 (by decide +kernel))
theorem value203 : Target.{u} 7 10141282173668590862920698822658 10141436918534693784157866426598 :=
  C28LongNumeric.leaf r203 (by decide) (by decide) ready203 (by decide +kernel) (by decide +kernel)
private def r204 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,5),1983140368,1,3⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready204 : r204.valid (C28ChordBounds.chord 10141282173668608876769448296450)=true :=
  C28LongCover.complete r204 (C28ChordBounds.chord 10141282173668608876769448296450) (by decide +kernel) (C28LongCover.check_sound r204 (by decide +kernel))
theorem value204 : Target.{u} 7 10141282173668608876769448296450 10141436918534711798487656431846 :=
  C28LongNumeric.leaf r204 (by decide) (by decide) ready204 (by decide +kernel) (by decide +kernel)
theorem value315 : Target.{u} 7 10141282173668608876769448296458 10141282176029801125953285652714 :=
  C28LongNumeric.leaf r204 (by decide) (by decide) ready204 (by decide +kernel) (by decide +kernel)
private def r205 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,5),31730063376⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready205 : r205.valid (C28ChordBounds.chord 10141282173668608876838167773186)=true :=
  C28LongCover.complete r205 (C28ChordBounds.chord 10141282173668608876838167773186) (by decide +kernel) (C28LongCover.check_sound r205 (by decide +kernel))
theorem value205 : Target.{u} 7 10141282173668608876838167773186 10141436918534711798556375908582 :=
  C28LongNumeric.leaf r205 (by decide) (by decide) ready205 (by decide +kernel) (by decide +kernel)
private def r206 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31747880976⟩,⟨(1,4),31761582096⟩,⟨(1,5),31745792016⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready206 : r206.valid (C28ChordBounds.chord 10141282174849182483088350117890)=true :=
  C28LongCover.complete r206 (C28ChordBounds.chord 10141282174849182483088350117890) (by decide +kernel) (C28LongCover.check_sound r206 (by decide +kernel))
theorem value206 : Target.{u} 7 10141282174849182483088350117890 10141436919715303419273787212006 :=
  C28LongNumeric.leaf r206 (by decide) (by decide) ready206 (by decide +kernel) (by decide +kernel)
private def r207 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,4),31761446016⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,3),(1,3),1,31761470336⟩]⟩]⟩
private theorem ready207 : r207.valid (C28ChordBounds.chord 10141282173668590862370939338754)=true :=
  C28LongCover.complete r207 (C28ChordBounds.chord 10141282173668590862370939338754) (by decide +kernel) (C28LongCover.check_sound r207 (by decide +kernel))
theorem value207 : Target.{u} 7 10141282173668590862370939338754 10141436919715303419273787736294 :=
  C28LongNumeric.leaf r207 (by decide) (by decide) ready207 (by decide +kernel) (by decide +kernel)
theorem value327 : Target.{u} 7 10141282173668590862370939338762 10141436918534711798487649616110 :=
  C28LongNumeric.leaf r207 (by decide) (by decide) ready207 (by decide +kernel) (by decide +kernel)
private def r208 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,3),31763538816⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready208 : r208.valid (C28ChordBounds.chord 10141282173668590862233500909570)=true :=
  C28LongCover.complete r208 (C28ChordBounds.chord 10141282173668590862233500909570) (by decide +kernel) (C28LongCover.check_sound r208 (by decide +kernel))
theorem value208 : Target.{u} 7 10141282173668590862233500909570 10141282177210365725004214829218 :=
  C28LongNumeric.leaf r208 (by decide) (by decide) ready208 (by decide +kernel) (by decide +kernel)
private def r209 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,3),31763538816⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready209 : r209.valid (C28ChordBounds.chord 10141282173668590862233509298178)=true :=
  C28LongCover.complete r209 (C28ChordBounds.chord 10141282173668590862233509298178) (by decide +kernel) (C28LongCover.check_sound r209 (by decide +kernel))
theorem value209 : Target.{u} 7 10141282173668590862233509298178 10141282177210365725004223217794 :=
  C28LongNumeric.leaf r209 (by decide) (by decide) ready209 (by decide +kernel) (by decide +kernel)
private def r210 : Rule 7 := ⟨1,1985229328,5,406032,0,6,[⟨(0,1),31763669376⟩,⟨(0,3),31763538816⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(1,6),31810794576⟩,⟨(2,3),31763694096⟩,⟨(2,6),30403626576⟩,⟨(3,6),31812883536⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩]⟩
private theorem ready210 : r210.valid (C28ChordBounds.chord 10141282173668590862233509298210)=true :=
  C28LongCover.complete r210 (C28ChordBounds.chord 10141282173668590862233509298210) (by decide +kernel) (C28LongCover.check_sound r210 (by decide +kernel))
theorem value210 : Target.{u} 7 10141282173668590862233509298210 10141282177210365725004223217826 :=
  C28LongNumeric.leaf r210 (by decide) (by decide) ready210 (by decide +kernel) (by decide +kernel)
private def r211 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,3),31763538816⟩,⟨(0,5),31727895936⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(2,7),32249369616⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready211 : r211.valid (C28ChordBounds.chord 10141282173668608876632010391554)=true :=
  C28LongCover.complete r211 (C28ChordBounds.chord 10141282173668608876632010391554) (by decide +kernel) (C28LongCover.check_sound r211 (by decide +kernel))
theorem value211 : Target.{u} 7 10141282173668608876632010391554 10141282177210383739402724311202 :=
  C28LongNumeric.leaf r211 (by decide) (by decide) ready211 (by decide +kernel) (by decide +kernel)
private def r212 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),30405964416⟩,⟨(0,3),31763538816⟩,⟨(0,4),30370321536⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready212 : r212.valid (C28ChordBounds.chord 10141282173668608876632018780162)=true :=
  C28LongCover.complete r212 (C28ChordBounds.chord 10141282173668608876632018780162) (by decide +kernel) (C28LongCover.check_sound r212 (by decide +kernel))
theorem value212 : Target.{u} 7 10141282173668608876632018780162 10141282177210383739402732699810 :=
  C28LongNumeric.leaf r212 (by decide) (by decide) ready212 (by decide +kernel) (by decide +kernel)
private def r213 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,6),1985098768,4,6⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready213 : r213.valid (C28ChordBounds.chord 10141282173668590862370939863042)=true :=
  C28LongCover.complete r213 (C28ChordBounds.chord 10141282173668590862370939863042) (by decide +kernel) (C28LongCover.check_sound r213 (by decide +kernel))
theorem value213 : Target.{u} 7 10141282173668590862370939863042 10141282176029792118822760349858 :=
  C28LongNumeric.leaf r213 (by decide) (by decide) ready213 (by decide +kernel) (by decide +kernel)
private def r214 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31747880976⟩,⟨(1,4),31761582096⟩,⟨(1,5),31745792016⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,5),31748272656⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready214 : r214.valid (C28ChordBounds.chord 10141282174849182483088351166466)=true :=
  C28LongCover.complete r214 (C28ChordBounds.chord 10141282174849182483088351166466) (by decide +kernel) (C28LongCover.check_sound r214 (by decide +kernel))
theorem value214 : Target.{u} 7 10141282174849182483088351166466 10141282177210383739540171653282 :=
  C28LongNumeric.leaf r214 (by decide) (by decide) ready214 (by decide +kernel) (by decide +kernel)
private def r215 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31767741216⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767871776⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready215 : r215.valid (C28ChordBounds.chord 10141282173668590862233500909574)=true :=
  C28LongCover.complete r215 (C28ChordBounds.chord 10141282173668590862233500909574) (by decide +kernel) (C28LongCover.check_sound r215 (by decide +kernel))
theorem value215 : Target.{u} 7 10141282173668590862233500909574 10141282177210383739540167458982 :=
  C28LongNumeric.leaf r215 (by decide) (by decide) ready215 (by decide +kernel) (by decide +kernel)
private def r216 : Rule 7 := ⟨1,1985229328,5,340496,0,5,[⟨(0,1),31763669376⟩,⟨(0,3),31763538816⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31767741216⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,5),31767871776⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩]⟩
private theorem ready216 : r216.valid (C28ChordBounds.chord 10141282173668590862233505103878)=true :=
  C28LongCover.complete r216 (C28ChordBounds.chord 10141282173668590862233505103878) (by decide +kernel) (C28LongCover.check_sound r216 (by decide +kernel))
theorem value216 : Target.{u} 7 10141282173668590862233505103878 10141282177210383739540171653286 :=
  C28LongNumeric.leaf r216 (by decide) (by decide) ready216 (by decide +kernel) (by decide +kernel)
private def r217 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,7),32264766816⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(3,6),1985229328,3,6⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,5),(3,6),1,31830070288⟩,⟨(3,5),(4,7),2,520783889760⟩,⟨(3,6),(4,7),2,520855499280⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready217 : r217.valid (C28ChordBounds.chord 10141282173668590862233500909634)=true :=
  C28LongCover.complete r217 (C28ChordBounds.chord 10141282173668590862233500909634) (by decide +kernel) (C28LongCover.check_sound r217 (by decide +kernel))
theorem value217 : Target.{u} 7 10141282173668590862233500909634 10141282177210383739540171653350 :=
  C28LongNumeric.leaf r217 (by decide) (by decide) ready217 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
