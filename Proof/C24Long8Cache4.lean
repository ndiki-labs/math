module
public meta import Lean.PrivateName
import all C26Long8Cache3
import all C26Long8Cache4
import all C28Long8Cache3
import all C28Long8Cache4
import all C24LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC24Long8
open C28LongRuleData C24LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C24Long8Cache4Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 8≤9 := by decide

private def r186 : Rule 8 := ⟨1,36344967696,6,6566416,0,6,[⟨(0,1),581519483280⟩,⟨(0,2),581519479440⟩,⟨(0,4),581517259920⟩,⟨(0,6),580945860240⟩,⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(1,6),580947110160⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,6),580985103120⟩,⟨(3,4),581519880720⟩,⟨(3,6),580985106960⟩,⟨(4,6),581586723600⟩],[⟨[⟨(0,3),36344967696,0,3⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,3),(1,3),1,581517288336⟩]⟩]⟩
private theorem ready186 : r186.valid (C28ChordBounds.chord 1329238137067091902677910866042290178)=true :=
  C28LongCover.complete r186 (C28ChordBounds.chord 1329238137067091902677910866042290178) (by decide +kernel) (C28LongCover.check_sound r186 (by decide +kernel))
theorem value186 : Target.{u} 8 21 4 1329238137067091902677910866042290178 1329258419940923069179432776444412390 :=
  C24LongNumeric.leaf r186 (by decide) (by decide) (by decide) ready186 (by decide +kernel) (by decide +kernel)
theorem value534 : Target.{u} 8 21 4 1329238137067091902677910866044387330 1329258419940923069215461504745996770 :=
  C24LongNumeric.leaf r186 (by decide) (by decide) (by decide) ready186 (by decide +kernel) (by decide +kernel)
private def r187 : Rule 8 := ⟨1,36344967696,6,5517840,0,5,[⟨(0,1),581519483280⟩,⟨(0,2),581519479440⟩,⟨(0,3),581503685520⟩,⟨(0,4),581517259920⟩,⟨(0,5),581501527440⟩,⟨(1,2),581519485200⟩,⟨(1,3),581503695120⟩,⟨(1,4),581517396240⟩,⟨(1,5),581501606160⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,5),581504148240⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩],[]⟩
private theorem ready187 : r187.valid (C28ChordBounds.chord 1329238137067090722086290148630986754)=true :=
  C28LongCover.complete r187 (C28ChordBounds.chord 1329238137067090722086290148630986754) (by decide +kernel) (C28LongCover.check_sound r187 (by decide +kernel))
theorem value187 : Target.{u} 8 21 4 1329238137067090722086290148630986754 1329258419940924249771053493855715814 :=
  C24LongNumeric.leaf r187 (by decide) (by decide) (by decide) ready187 (by decide +kernel) (by decide +kernel)
theorem value545 : Target.{u} 8 21 4 1329238137067090722086290148633083906 1329258419940924249807082290876776902 :=
  C24LongNumeric.leaf r187 (by decide) (by decide) (by decide) ready187 (by decide +kernel) (by decide +kernel)
private abbrev r188 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r160
private theorem ready188 : r188.valid (C28ChordBounds.chord 1329238137067089541494669980975497218)=true :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready160
theorem value188 : Target.{u} 8 21 4 1329238137067089541494669980975497218 1329258419940924249771054043611529702 :=
  C24LongNumeric.leaf r188 (by decide) (by decide) (by decide) ready188 (by decide +kernel) (by decide +kernel)
private abbrev r189 : Rule 8 :=
  C24Long8Cache4Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r148
private theorem ready189 : r189.valid (C28ChordBounds.chord 1329238137067094263861152163425419266)=true :=
  C24Long8Cache4Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready148
theorem value189 : Target.{u} 8 21 4 1329238137067094263861152163425419266 1329238137067094263933211063160144358 :=
  C24LongNumeric.leaf r189 (by decide) (by decide) (by decide) ready189 (by decide +kernel) (by decide +kernel)
theorem value684 : Target.{u} 8 21 4 1329238137067094263861152163425419274 1329258419631440420514307338605953518 :=
  C24LongNumeric.leaf r189 (by decide) (by decide) (by decide) ready189 (by decide +kernel) (by decide +kernel)
private abbrev r190 : Rule 8 :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r164
private theorem ready190 : r190.valid (C28ChordBounds.chord 1329258419476697915531576110676705282)=true :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready164
theorem value190 : Target.{u} 8 21 4 1329258419476697915531576110676705282 1329258419476697915603635010411430374 :=
  C24LongNumeric.leaf r190 (by decide) (by decide) (by decide) ready190 (by decide +kernel) (by decide +kernel)
private def r191 : Rule 8 := ⟨1,36344967696,5,484675,3,7,[⟨(3,4),581519880720⟩,⟨(3,5),567897649680⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,6),36344967696,3,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(3,6),(4,7),2,9321243554320⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩]⟩
private theorem ready191 : r191.valid (C28ChordBounds.chord 1329238137067094263861152713181233154)=true :=
  C28LongCover.complete r191 (C28ChordBounds.chord 1329238137067094263861152713181233154) (by decide +kernel) (C28LongCover.check_sound r191 (by decide +kernel))
theorem value191 : Target.{u} 8 21 4 1329238137067094263861152713181233154 1329258419476697915603635560167244262 :=
  C24LongNumeric.leaf r191 (by decide) (by decide) (by decide) ready191 (by decide +kernel) (by decide +kernel)
private abbrev r192 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r163
private theorem ready192 : r192.valid (C28ChordBounds.chord 1329238137067094263861152163429613570)=true :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready163
theorem value192 : Target.{u} 8 21 4 1329238137067094263861152163429613570 1329258419476697915603635560171438566 :=
  C24LongNumeric.leaf r192 (by decide) (by decide) (by decide) ready192 (by decide +kernel) (by decide +kernel)
private abbrev r193 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r164
private theorem ready193 : r193.valid (C28ChordBounds.chord 1329238137376579273682497232150200322)=true :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready164
theorem value193 : Target.{u} 8 21 4 1329238137376579273682497232150200322 1329258419786182925424980628887831014 :=
  C24LongNumeric.leaf r193 (by decide) (by decide) (by decide) ready193 (by decide +kernel) (by decide +kernel)
theorem value685 : Target.{u} 8 21 4 1329238137376579273682497232150200330 1329258419940925430335652407330734574 :=
  C24LongNumeric.leaf r193 (by decide) (by decide) (by decide) ready193 (by decide +kernel) (by decide +kernel)
private def r194 : Rule 8 := ⟨1,36344967696,6,6636320,0,6,[⟨(0,3),568385938320⟩,⟨(0,4),572959896720⟩,⟨(0,5),567776077200⟩,⟨(0,6),580126004880⟩,⟨(2,3),581519512080⟩,⟨(2,5),567784335120⟩,⟨(2,6),572357437200⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(3,5),36344967696,3,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(0,2),(3,5),2,9086630826640⟩,⟨(0,2),(3,6),2,9157850108560⟩,⟨(3,5),(3,6),1,568432682768⟩]⟩,⟨[⟨(2,4),36344967696,2,4⟩],[]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready194 : r194.valid (C28ChordBounds.chord 1329238137376579273682497232158588930)=true :=
  C28LongCover.complete r194 (C28ChordBounds.chord 1329238137376579273682497232158588930) (by decide +kernel) (C28LongCover.check_sound r194 (by decide +kernel))
theorem value194 : Target.{u} 8 21 4 1329238137376579273682497232158588930 1329258419786182925424980628896219622 :=
  C24LongNumeric.leaf r194 (by decide) (by decide) (by decide) ready194 (by decide +kernel) (by decide +kernel)
theorem value214 : Target.{u} 8 21 4 1329238137376580454274117949569892354 1329258419786186467199842781130129894 :=
  C24LongNumeric.leaf r194 (by decide) (by decide) (by decide) ready194 (by decide +kernel) (by decide +kernel)
private abbrev r195 : Rule 8 :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r157
private theorem ready195 : r195.valid (C28ChordBounds.chord 1329238137067096625044393598248026114)=true :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready157
theorem value195 : Target.{u} 8 21 4 1329238137067096625044393598248026114 1329258419476700276786876445237707238 :=
  C24LongNumeric.leaf r195 (by decide) (by decide) (by decide) ready195 (by decide +kernel) (by decide +kernel)
private abbrev r196 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r175
private theorem ready196 : r196.valid (C28ChordBounds.chord 1329238137067096625044394148003840002)=true :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready175
theorem value196 : Target.{u} 8 21 4 1329238137067096625044394148003840002 1329258419476700276786876994993521126 :=
  C24LongNumeric.leaf r196 (by decide) (by decide) (by decide) ready196 (by decide +kernel) (by decide +kernel)
private abbrev r198 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r177
private theorem ready198 : r198.valid (C28ChordBounds.chord 1329238137376581634865738666972807170)=true :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready177
theorem value198 : Target.{u} 8 21 4 1329238137376581634865738666972807170 1329258419786185286608222063718826470 :=
  C24LongNumeric.leaf r198 (by decide) (by decide) (by decide) ready198 (by decide +kernel) (by decide +kernel)
private abbrev r199 : Rule 8 :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r175
private theorem ready199 : r199.valid (C28ChordBounds.chord 1329238137067094263870159362680160258)=true :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready175
theorem value199 : Target.{u} 8 21 4 1329238137067094263870159362680160258 1329258419786182925433987278389903846 :=
  C24LongNumeric.leaf r199 (by decide) (by decide) (by decide) ready199 (by decide +kernel) (by decide +kernel)
private abbrev r201 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache4 Erdos556External.TeamC26Long8.r193
private theorem ready201 : r201.valid (C28ChordBounds.chord 1329238137067094263870159912435974146)=true :=
  C24Long8Cache4Imported% C26Long8Cache4 Erdos556External.TeamC26Long8.ready193
theorem value201 : Target.{u} 8 21 4 1329238137067094263870159912435974146 1329258419786182925433987828146766310 :=
  C24LongNumeric.leaf r201 (by decide) (by decide) (by decide) ready201 (by decide +kernel) (by decide +kernel)
theorem value217 : Target.{u} 8 21 4 1329238137067095444461780629847277570 1329258419786186467208849980384870886 :=
  C24LongNumeric.leaf r201 (by decide) (by decide) (by decide) ready201 (by decide +kernel) (by decide +kernel)
private abbrev r202 : Rule 8 :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r181
private theorem ready202 : r202.valid (C28ChordBounds.chord 1329238137067094263870159362684354562)=true :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready181
theorem value202 : Target.{u} 8 21 4 1329238137067094263870159362684354562 1329258419786182925433987828150960614 :=
  C24LongNumeric.leaf r202 (by decide) (by decide) (by decide) ready202 (by decide +kernel) (by decide +kernel)
private abbrev r203 : Rule 8 :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r180
private theorem ready203 : r203.valid (C28ChordBounds.chord 1329238137067096625053400797502767106)=true :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready180
theorem value203 : Target.{u} 8 21 4 1329238137067096625053400797502767106 1329258419786185286617229262973567462 :=
  C24LongNumeric.leaf r203 (by decide) (by decide) (by decide) ready203 (by decide +kernel) (by decide +kernel)
private abbrev r204 : Rule 8 :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r150
private theorem ready204 : r204.valid (C28ChordBounds.chord 1329238137067095444452772880836722690)=true :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready150
theorem value204 : Target.{u} 8 21 4 1329238137067095444452772880836722690 1329258419476701457378497574957482438 :=
  C24LongNumeric.leaf r204 (by decide) (by decide) (by decide) ready204 (by decide +kernel) (by decide +kernel)
theorem value205 : Target.{u} 8 21 4 1329238137067095444452772880845111298 1329238137067097805708073627714585030 :=
  C24LongNumeric.leaf r204 (by decide) (by decide) (by decide) ready204 (by decide +kernel) (by decide +kernel)
private def r206 : Rule 8 := ⟨1,36344967696,5,480032,0,7,[⟨(0,3),568385938320⟩,⟨(0,5),577423754640⟩,⟨(0,7),576938186640⟩,⟨(2,3),581519512080⟩,⟨(2,5),567784335120⟩,⟨(2,7),576938219280⟩,⟨(3,5),581504152080⟩,⟨(3,7),568386466320⟩,⟨(5,7),577561178640⟩],[⟨[⟨(0,2),36344967696,0,2⟩],[]⟩]⟩
private theorem ready206 : r206.valid (C28ChordBounds.chord 1329258419476699096123196828096397314)=true :=
  C28LongCover.complete r206 (C28ChordBounds.chord 1329258419476699096123196828096397314) (by decide +kernel) (C28LongCover.check_sound r206 (by decide +kernel))
theorem value206 : Target.{u} 8 21 4 1329258419476699096123196828096397314 1329258419476701457378497574965871046 :=
  C24LongNumeric.leaf r206 (by decide) (by decide) (by decide) ready206 (by decide +kernel) (by decide +kernel)
private abbrev r207 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r167
private theorem ready207 : r207.valid (C28ChordBounds.chord 1329238137067095444452772880836722722)=true :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready167
theorem value207 : Target.{u} 8 21 4 1329238137067095444452772880836722722 1329258419476701457378497574965871078 :=
  C24LongNumeric.leaf r207 (by decide) (by decide) (by decide) ready207 (by decide +kernel) (by decide +kernel)
private abbrev r208 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r166
private theorem ready208 : r208.valid (C28ChordBounds.chord 1329238137067095444452772880837246978)=true :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready166
theorem value208 : Target.{u} 8 21 4 1329238137067095444452772880837246978 1329258419476701457378497574966395362 :=
  C24LongNumeric.leaf r208 (by decide) (by decide) (by decide) ready208 (by decide +kernel) (by decide +kernel)
private def r209 : Rule 8 := ⟨1,36344967696,5,344865,1,5,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),581519872800⟩,⟨(1,5),581504144160⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,5),581504148240⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩],[]⟩
private theorem ready209 : r209.valid (C28ChordBounds.chord 1329238137067090722086290011192033286)=true :=
  C28LongCover.complete r209 (C28ChordBounds.chord 1329238137067090722086290011192033286) (by decide +kernel) (C28LongCover.check_sound r209 (by decide +kernel))
theorem value209 : Target.{u} 8 21 4 1329238137067095444452772880837246982 1329258419476701457378497574966395366 :=
  C24LongNumeric.leaf r209 (by decide) (by decide) (by decide) ready209 (by decide +kernel) (by decide +kernel)
theorem value820 : Target.{u} 8 21 4 1329238137067090722086290011192033294 1329258419476696735075064481629078014 :=
  C24LongNumeric.leaf r209 (by decide) (by decide) (by decide) ready209 (by decide +kernel) (by decide +kernel)
private def r213 : Rule 8 := ⟨1,36344967696,5,480305,1,7,[⟨(1,3),572412541200⟩,⟨(1,4),572961016080⟩,⟨(1,5),580412397840⟩,⟨(1,7),572911679760⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(3,7),572412998160⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩,⟨(5,7),582326956560⟩],[]⟩
private theorem ready213 : r213.valid (C28ChordBounds.chord 1329238137376575731907635629672103938)=true :=
  C28LongCover.complete r213 (C28ChordBounds.chord 1329238137376575731907635629672103938) (by decide +kernel) (C28LongCover.check_sound r213 (by decide +kernel))
theorem value213 : Target.{u} 8 21 4 1329238137376580454274118499317317634 1329258419786186467199842781121741286 :=
  C24LongNumeric.leaf r213 (by decide) (by decide) (by decide) ready213 (by decide +kernel) (by decide +kernel)
private abbrev r215 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r192
private theorem ready215 : r215.valid (C28ChordBounds.chord 1329238137067095444461780080091463682)=true :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready192
theorem value215 : Target.{u} 8 21 4 1329238137067095444461780080091463682 1329258419786186467208849430629056994 :=
  C24LongNumeric.leaf r215 (by decide) (by decide) (by decide) ready215 (by decide +kernel) (by decide +kernel)
private def r216 : Rule 8 := ⟨1,36344967696,6,7684897,1,7,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),581518528800⟩,⟨(1,5),581501817120⟩,⟨(1,7),567831662880⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581501817360⟩,⟨(2,7),567831663120⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),582310244880⟩,⟨(5,7),582326956560⟩],[]⟩
private theorem ready216 : r216.valid (C28ChordBounds.chord 1329238137067095444461780080091463686)=true :=
  C28LongCover.complete r216 (C28ChordBounds.chord 1329238137067095444461780080091463686) (by decide +kernel) (C28LongCover.check_sound r216 (by decide +kernel))
theorem value216 : Target.{u} 8 21 4 1329238137067095444461780080091463686 1329258419786186467208849430629056998 :=
  C24LongNumeric.leaf r216 (by decide) (by decide) (by decide) ready216 (by decide +kernel) (by decide +kernel)
private abbrev r218 : Rule 8 :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r153
private theorem ready218 : r218.valid (C28ChordBounds.chord 1329238137067094263879166561934901250)=true :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready153
theorem value218 : Target.{u} 8 21 4 1329238137067094263879166561934901250 1329258419476699096213270057604350438 :=
  C24LongNumeric.leaf r218 (by decide) (by decide) (by decide) ready218 (by decide +kernel) (by decide +kernel)
theorem value686 : Target.{u} 8 21 4 1329238137067094263879166561934901258 1329258419940925430353666805840216558 :=
  C24LongNumeric.leaf r218 (by decide) (by decide) (by decide) ready218 (by decide +kernel) (by decide +kernel)
private abbrev r220 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r182
private theorem ready220 : r220.valid (C28ChordBounds.chord 1329238137067094263879166561939095554)=true :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready182
theorem value220 : Target.{u} 8 21 4 1329238137067094263879166561939095554 1329258419476699096213270126328021478 :=
  C24LongNumeric.leaf r220 (by decide) (by decide) (by decide) ready220 (by decide +kernel) (by decide +kernel)
private def r221 : Rule 8 := ⟨1,36344967696,5,480306,2,7,[⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(2,7),572361511440⟩,⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩,⟨(5,7),568436601360⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩]⟩
private theorem ready221 : r221.valid (C28ChordBounds.chord 1329238137376579273700511630659682306)=true :=
  C28LongCover.complete r221 (C28ChordBounds.chord 1329238137376579273700511630659682306) (by decide +kernel) (C28LongCover.check_sound r221 (by decide +kernel))
theorem value221 : Target.{u} 8 21 4 1329238137376579273700511630659682306 1329258419786184106034615195052802534 :=
  C24LongNumeric.leaf r221 (by decide) (by decide) (by decide) ready221 (by decide +kernel) (by decide +kernel)
private abbrev r222 : Rule 8 :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r160
private theorem ready222 : r222.valid (C28ChordBounds.chord 1329238137067096625062407996757508098)=true :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready160
theorem value222 : Target.{u} 8 21 4 1329238137067096625062407996757508098 1329258419476701457396511561146434022 :=
  C24LongNumeric.leaf r222 (by decide) (by decide) (by decide) ready222 (by decide +kernel) (by decide +kernel)
private def r223 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(2,7),582273488400⟩,⟨(3,4),581519880720⟩,⟨(3,5),568921240080⟩,⟨(3,6),580985106960⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,6),581587710480⟩,⟨(5,7),568971375120⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,4),36344967696,2,4⟩],[]⟩,⟨[⟨(2,6),36311544336,2,4⟩],[]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready223 : r223.valid (C28ChordBounds.chord 1329238137067096625062407996761702402)=true :=
  C28LongCover.complete r223 (C28ChordBounds.chord 1329238137067096625062407996761702402) (by decide +kernel) (C28LongCover.check_sound r223 (by decide +kernel))
theorem value223 : Target.{u} 8 21 4 1329238137067096625062407996761702402 1329258419476701457396511561150628326 :=
  C24LongNumeric.leaf r223 (by decide) (by decide) (by decide) ready223 (by decide +kernel) (by decide +kernel)
private abbrev r225 : Rule 8 :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r177
private theorem ready225 : r225.valid (C28ChordBounds.chord 1329238137067094263888173761189642242)=true :=
  C24Long8Cache4Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready177
theorem value225 : Target.{u} 8 21 4 1329238137067094263888173761189642242 1329258419786186467226863622971720166 :=
  C24LongNumeric.leaf r225 (by decide) (by decide) (by decide) ready225 (by decide +kernel) (by decide +kernel)
private def r226 : Rule 8 := ⟨1,36344967696,6,7684897,1,7,[⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(1,7),568314984720⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581486088720⟩,⟨(2,7),568334979600⟩,⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),569475674640⟩,⟨(5,7),568436601360⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(1,5),36342878736,1,3⟩],[]⟩,⟨[⟨(3,5),36344967696,3,5⟩],[]⟩]⟩
private theorem ready226 : r226.valid (C28ChordBounds.chord 1329238137067094263888173898628595714)=true :=
  C28LongCover.complete r226 (C28ChordBounds.chord 1329238137067094263888173898628595714) (by decide +kernel) (C28LongCover.check_sound r226 (by decide +kernel))
theorem value226 : Target.{u} 8 21 4 1329238137067094263888173898628595714 1329258419786186467226863760410673638 :=
  C24LongNumeric.leaf r226 (by decide) (by decide) (by decide) ready226 (by decide +kernel) (by decide +kernel)
private def r227 : Rule 8 := ⟨1,36344967696,6,7684897,1,7,[⟨(1,2),581519485200⟩,⟨(1,3),581519423760⟩,⟨(1,4),581518379280⟩,⟨(1,5),581483911440⟩,⟨(1,7),567528552720⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581486088720⟩,⟨(2,7),568334979600⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),569475674640⟩,⟨(5,7),568436601360⟩],[]⟩
private theorem ready227 : r227.valid (C28ChordBounds.chord 1329238137067094263888173829909118978)=true :=
  C28LongCover.complete r227 (C28ChordBounds.chord 1329238137067094263888173829909118978) (by decide +kernel) (C28LongCover.check_sound r227 (by decide +kernel))
theorem value227 : Target.{u} 8 21 4 1329238137067094263888173829909118978 1329258419786186467226863829130150374 :=
  C24LongNumeric.leaf r227 (by decide) (by decide) (by decide) ready227 (by decide +kernel) (by decide +kernel)
private def r228 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,3),568386009360⟩,⟨(1,4),580414425360⟩,⟨(1,5),567782299920⟩,⟨(1,6),580412336400⟩,⟨(1,7),568381831440⟩,⟨(3,4),581519880720⟩,⟨(3,5),568432423440⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,6),581587710480⟩,⟨(5,7),568436601360⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,6),36344967696,3,6⟩],[]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready228 : r228.valid (C28ChordBounds.chord 1329238137067094263879167111690715138)=true :=
  C28LongCover.complete r228 (C28ChordBounds.chord 1329238137067094263879167111690715138) (by decide +kernel) (C28LongCover.check_sound r228 (by decide +kernel))
theorem value228 : Target.{u} 8 21 4 1329238137067094263879167111690715138 1329258419786186467226864378885964262 :=
  C24LongNumeric.leaf r228 (by decide) (by decide) (by decide) ready228 (by decide +kernel) (by decide +kernel)
private abbrev r229 : Rule 8 :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r187
private theorem ready229 : r229.valid (C28ChordBounds.chord 1329238137067094263879166561943289858)=true :=
  C24Long8Cache4Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready187
theorem value229 : Target.{u} 8 21 4 1329238137067094263879166561943289858 1329258419786186467226863279382725094 :=
  C24LongNumeric.leaf r229 (by decide) (by decide) (by decide) ready229 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC24Long8
