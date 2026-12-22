module
import Lean
import all RamseyC11.CliqueEarChecking

import all RamseyC11.EightEdgeEars.Part01Segment005


section
namespace RamseyC11.CliqueProfiles.TrianglePathBank

open ExactPathReplay

set_option maxHeartbeats 0

def w46080 : WordWitness 11 := ⟨797305816440, 9, 7, 10, 9025066453434893, by decide +kernel⟩
def w46081 : WordWitness 11 := ⟨797305817206, 9, 5, 10, 9025066470735885, by decide +kernel⟩
def w46082 : WordWitness 11 := ⟨797305820792, 9, 7, 10, 9025066453975109, by decide +kernel⟩
def w46083 : WordWitness 11 := ⟨797305828948, 9, 3, 10, 9025066319790597, by decide +kernel⟩
def w46084 : WordWitness 11 := ⟨797306078840, 9, 7, 10, 9025066453967492, by decide +kernel⟩
def w46085 : WordWitness 11 := ⟨797306157140, 9, 3, 10, 9025066487515652, by decide +kernel⟩
def w46086 : WordWitness 11 := ⟨797306225750, 9, 5, 10, 9025066469769732, by decide +kernel⟩
def w46087 : WordWitness 11 := ⟨797306275175, 9, 6, 10, 9025066340729348, by decide +kernel⟩
def w46088 : WordWitness 11 := ⟨797306287685, 9, 4, 10, 9025066458161668, by decide +kernel⟩
def w46089 : WordWitness 11 := ⟨797309150840, 9, 7, 10, 9025066453961488, by decide +kernel⟩
def w46090 : WordWitness 11 := ⟨797311390738, 9, 1, 10, 9025066319888905, by decide +kernel⟩
def w46091 : WordWitness 11 := ⟨797312160854, 9, 5, 10, 9025066331292169, by decide +kernel⟩
def w46092 : WordWitness 11 := ⟨797312439329, 9, 0, 10, 9025066394206737, by decide +kernel⟩
def w46093 : WordWitness 11 := ⟨797312508961, 9, 0, 10, 9025066462355473, by decide +kernel⟩
def w46094 : WordWitness 11 := ⟨797312509217, 9, 0, 10, 9025066462363777, by decide +kernel⟩
def w46095 : WordWitness 11 := ⟨797312509220, 9, 3, 10, 9025066462363792, by decide +kernel⟩
def w46096 : WordWitness 11 := ⟨797312509249, 9, 0, 10, 9025066462364168, by decide +kernel⟩
def w46097 : WordWitness 11 := ⟨797322589543, 9, 6, 10, 9025341197664531, by decide +kernel⟩
def w46098 : WordWitness 11 := ⟨797322729080, 9, 7, 10, 9025341331882260, by decide +kernel⟩
def w46099 : WordWitness 11 := ⟨797341520743, 9, 6, 10, 9025890953466387, by decide +kernel⟩
def w46100 : WordWitness 11 := ⟨797341529720, 9, 7, 10, 9025891087684116, by decide +kernel⟩
def w46101 : WordWitness 11 := ⟨797343974162, 9, 1, 10, 9025891096084483, by decide +kernel⟩
def w46102 : WordWitness 11 := ⟨797343974177, 9, 0, 10, 9025891096084485, by decide +kernel⟩
def w46103 : WordWitness 11 := ⟨797343974180, 9, 3, 10, 9025891096084500, by decide +kernel⟩
def w46104 : WordWitness 11 := ⟨797359481143, 9, 6, 10, 9026990464188947, by decide +kernel⟩
def w46105 : WordWitness 11 := ⟨797359481720, 9, 7, 10, 9026990598406676, by decide +kernel⟩
def w46106 : WordWitness 11 := ⟨797361508933, 9, 4, 10, 9026990465221139, by decide +kernel⟩
def w46107 : WordWitness 11 := ⟨797391152450, 9, 1, 10, 9033587543392784, by decide +kernel⟩
def w46108 : WordWitness 11 := ⟨797395267877, 9, 4, 10, 9033587669078147, by decide +kernel⟩
def w46109 : WordWitness 11 := ⟨797395276562, 9, 1, 10, 9033587669090563, by decide +kernel⟩
def w46110 : WordWitness 11 := ⟨797395276577, 9, 0, 10, 9033587669090565, by decide +kernel⟩
def w46111 : WordWitness 11 := ⟨799420995975, 9, 6, 10, 18014574737359395, by decide +kernel⟩
def w46112 : WordWitness 11 := ⟨799421012086, 9, 5, 10, 18014572590923811, by decide +kernel⟩
def w46113 : WordWitness 11 := ⟨799427556948, 9, 3, 10, 18014570711892481, by decide +kernel⟩
def w46114 : WordWitness 11 := ⟨799455680630, 9, 5, 10, 18014574738407972, by decide +kernel⟩
def w46115 : WordWitness 11 := ⟨799688443512, 9, 7, 10, 18014673522664067, by decide +kernel⟩
def w46116 : WordWitness 11 := ⟨799688444295, 9, 6, 10, 18014710028829315, by decide +kernel⟩
def w46117 : WordWitness 11 := ⟨799688464502, 9, 5, 10, 18014712177361027, by decide +kernel⟩
def w46118 : WordWitness 11 := ⟨799688530036, 9, 3, 10, 18014716471543811, by decide +kernel⟩
def w46119 : WordWitness 11 := ⟨799688591717, 9, 4, 10, 18014716471361539, by decide +kernel⟩
def w46120 : WordWitness 11 := ⟨799688639847, 9, 6, 10, 18014673409425923, by decide +kernel⟩
def w46121 : WordWitness 11 := ⟨799688651862, 9, 5, 10, 18014673526080003, by decide +kernel⟩
def w46122 : WordWitness 11 := ⟨799688705400, 9, 7, 10, 18014676206486019, by decide +kernel⟩
def w46123 : WordWitness 11 := ⟨799688713543, 9, 6, 10, 18014682514473475, by decide +kernel⟩
def w46124 : WordWitness 11 := ⟨799688714053, 9, 4, 10, 18014682515505667, by decide +kernel⟩
def w46125 : WordWitness 11 := ⟨799690549639, 9, 6, 10, 18014716471296522, by decide +kernel⟩
def w46126 : WordWitness 11 := ⟨799691532169, 9, 8, 10, 18014707882402370, by decide +kernel⟩
def w46127 : WordWitness 11 := ⟨799693755433, 9, 8, 10, 18014673925358098, by decide +kernel⟩
def w46128 : WordWitness 11 := ⟨799693903444, 9, 3, 10, 18014716471329282, by decide +kernel⟩
def w46129 : WordWitness 11 := ⟨799694873922, 9, 1, 10, 18014673524769298, by decide +kernel⟩
def w46130 : WordWitness 11 := ⟨799694873929, 9, 8, 10, 18014675672252930, by decide +kernel⟩
def w46131 : WordWitness 11 := ⟨799695991894, 9, 5, 10, 18014708150059522, by decide +kernel⟩
def w46132 : WordWitness 11 := ⟨799704110713, 9, 8, 10, 18014690568323597, by decide +kernel⟩
def w46133 : WordWitness 11 := ⟨799704110729, 9, 8, 10, 18014707814253069, by decide +kernel⟩
def w46134 : WordWitness 11 := ⟨799704110985, 9, 8, 10, 18014707881869837, by decide +kernel⟩
def w46135 : WordWitness 11 := ⟨799704111222, 9, 5, 10, 18014673556210189, by decide +kernel⟩
def w46136 : WordWitness 11 := ⟨799704123237, 9, 4, 10, 18014673539448845, by decide +kernel⟩
def w46137 : WordWitness 11 := ⟨799704172152, 9, 7, 10, 18014673522664005, by decide +kernel⟩
def w46138 : WordWitness 11 := ⟨799704320357, 9, 4, 10, 18014716471328773, by decide +kernel⟩
def w46139 : WordWitness 11 := ⟨799704450134, 9, 5, 10, 18014708032356869, by decide +kernel⟩
def w46140 : WordWitness 11 := ⟨799704450885, 9, 4, 10, 18014708150043141, by decide +kernel⟩
def w46141 : WordWitness 11 := ⟨799707335015, 9, 6, 10, 18014716371665428, by decide +kernel⟩
def w46142 : WordWitness 11 := ⟨799707466085, 9, 4, 10, 18014716471558164, by decide +kernel⟩
def w46143 : WordWitness 11 := ⟨799707526745, 9, 8, 10, 18014677834416148, by decide +kernel⟩
def w46144 : WordWitness 11 := ⟨799707596630, 9, 5, 10, 18014710029369364, by decide +kernel⟩
def w46145 : WordWitness 11 := ⟨799708309385, 9, 8, 10, 18014707882402436, by decide +kernel⟩
def w46146 : WordWitness 11 := ⟨799708444820, 9, 3, 10, 18014710029893764, by decide +kernel⟩
def w46147 : WordWitness 11 := ⟨799709693765, 9, 4, 10, 18014716471544324, by decide +kernel⟩
def w46148 : WordWitness 11 := ⟨799710680660, 9, 3, 10, 18014716471362052, by decide +kernel⟩
def w46149 : WordWitness 11 := ⟨799711651137, 9, 0, 10, 18014673526866444, by decide +kernel⟩
def w46150 : WordWitness 11 := ⟨799711774565, 9, 4, 10, 18014709900132356, by decide +kernel⟩
def w46151 : WordWitness 11 := ⟨799712629880, 9, 7, 10, 18014682648691204, by decide +kernel⟩
def w46152 : WordWitness 11 := ⟨799712744534, 9, 5, 10, 18014708286112268, by decide +kernel⟩
def w46153 : WordWitness 11 := ⟨799712757095, 9, 6, 10, 18014708301840900, by decide +kernel⟩
def w46154 : WordWitness 11 := ⟨799712768325, 9, 4, 10, 18014708418249228, by decide +kernel⟩
def w46155 : WordWitness 11 := ⟨799738534006, 9, 5, 10, 18014708150829105, by decide +kernel⟩
def w46156 : WordWitness 11 := ⟨799793300105, 9, 8, 10, 18014707752518160, by decide +kernel⟩
def w46157 : WordWitness 11 := ⟨799795668260, 9, 3, 10, 18014716471427216, by decide +kernel⟩
def w46158 : WordWitness 11 := ⟨799811195945, 9, 8, 10, 18014674067931664, by decide +kernel⟩
def w46159 : WordWitness 11 := ⟨799829070934, 9, 5, 10, 18014708955136520, by decide +kernel⟩
def w46160 : WordWitness 11 := ⟨799829075030, 9, 5, 10, 18014708955169296, by decide +kernel⟩
def w46161 : WordWitness 11 := ⟨799972480632, 9, 7, 10, 18014948400578835, by decide +kernel⟩
def w46162 : WordWitness 11 := ⟨799974713225, 9, 8, 10, 18014982760317204, by decide +kernel⟩
def w46163 : WordWitness 11 := ⟨800562746232, 9, 7, 10, 18016597667103251, by decide +kernel⟩
def w46164 : WordWitness 11 := ⟨800562755465, 9, 8, 10, 18016632026841620, by decide +kernel⟩
def w46165 : WordWitness 11 := ⟨800600961316, 9, 3, 10, 18016633101484051, by decide +kernel⟩
def w46166 : WordWitness 11 := ⟨800600961605, 9, 4, 10, 18016633101484564, by decide +kernel⟩
def w46167 : WordWitness 11 := ⟨801316632148, 9, 3, 10, 18031991233495558, by decide +kernel⟩
def w46168 : WordWitness 11 := ⟨801317938963, 9, 2, 10, 18031991233495570, by decide +kernel⟩
def w46169 : WordWitness 11 := ⟨801331365224, 9, 7, 10, 18031991836394003, by decide +kernel⟩
def w46170 : WordWitness 11 := ⟨801331365496, 9, 7, 10, 18031991904542739, by decide +kernel⟩
def w46171 : WordWitness 11 := ⟨801331370102, 9, 5, 10, 18031991938089091, by decide +kernel⟩
def w46172 : WordWitness 11 := ⟨801331381334, 9, 5, 10, 18031991790256643, by decide +kernel⟩
def w46173 : WordWitness 11 := ⟨801332348264, 9, 7, 10, 18031991836393997, by decide +kernel⟩
def w46174 : WordWitness 11 := ⟨801332360788, 9, 3, 10, 18031991770366469, by decide +kernel⟩
def w46175 : WordWitness 11 := ⟨801332365157, 9, 4, 10, 18031991906648069, by decide +kernel⟩
def w46176 : WordWitness 11 := ⟨801335682680, 9, 7, 10, 18031991904537360, by decide +kernel⟩
def w46177 : WordWitness 11 := ⟨801335683190, 9, 5, 10, 18031991908729616, by decide +kernel⟩
def w46178 : WordWitness 11 := ⟨801339040325, 9, 4, 10, 18031991912925712, by decide +kernel⟩
def w46179 : WordWitness 11 := ⟨801348146808, 9, 7, 10, 18031992978292873, by decide +kernel⟩
def w46180 : WordWitness 11 := ⟨801348199783, 9, 6, 10, 18031992844075150, by decide +kernel⟩
def w46181 : WordWitness 11 := ⟨801349269080, 9, 7, 10, 18031992877760532, by decide +kernel⟩
def w46182 : WordWitness 11 := ⟨801349273445, 9, 4, 10, 18031992986681364, by decide +kernel⟩
def w46183 : WordWitness 11 := ⟨801350166136, 9, 7, 10, 18031992978278435, by decide +kernel⟩
def w46184 : WordWitness 11 := ⟨801352589624, 9, 7, 10, 18031992851417603, by decide +kernel⟩
def w46185 : WordWitness 11 := ⟨801352593704, 9, 7, 10, 18031992847225347, by decide +kernel⟩
def w46186 : WordWitness 11 := ⟨801352611889, 9, 0, 10, 18031992986681858, by decide +kernel⟩
def w46187 : WordWitness 11 := ⟨801368052600, 9, 7, 10, 18031995124843027, by decide +kernel⟩
def w46188 : WordWitness 11 := ⟨801370485028, 9, 3, 10, 18031994991689747, by decide +kernel⟩
def w46189 : WordWitness 11 := ⟨801370506002, 9, 1, 10, 18031995134164995, by decide +kernel⟩
def w46190 : WordWitness 11 := ⟨801370506017, 9, 0, 10, 18031995134164997, by decide +kernel⟩
def w46191 : WordWitness 11 := ⟨801370506020, 9, 3, 10, 18031995134165012, by decide +kernel⟩
def w46192 : WordWitness 11 := ⟨801385878392, 9, 7, 10, 18031999419826307, by decide +kernel⟩
def w46193 : WordWitness 11 := ⟨801385943623, 9, 6, 10, 18031999285739795, by decide +kernel⟩
def w46194 : WordWitness 11 := ⟨801385948280, 9, 7, 10, 18031999419957524, by decide +kernel⟩
def w46195 : WordWitness 11 := ⟨801386033938, 9, 1, 10, 18031999285871107, by decide +kernel⟩
def w46196 : WordWitness 11 := ⟨801386033953, 9, 0, 10, 18031999285871109, by decide +kernel⟩
def w46197 : WordWitness 11 := ⟨801386035250, 9, 1, 10, 18031999428346372, by decide +kernel⟩
def w46198 : WordWitness 11 := ⟨801386279204, 9, 3, 10, 18031999327420435, by decide +kernel⟩
def w46199 : WordWitness 11 := ⟨801388045400, 9, 7, 10, 18031999320195604, by decide +kernel⟩
def w46200 : WordWitness 11 := ⟨801388110133, 9, 4, 10, 18031999286771987, by decide +kernel⟩
def w46201 : WordWitness 11 := ⟨801388122898, 9, 1, 10, 18031999286772483, by decide +kernel⟩
def w46202 : WordWitness 11 := ⟨801388122913, 9, 0, 10, 18031999286772485, by decide +kernel⟩
def w46203 : WordWitness 11 := ⟨801388377121, 9, 0, 10, 18031999429115953, by decide +kernel⟩
def w46204 : WordWitness 11 := ⟨801403908388, 9, 3, 10, 18032007876460819, by decide +kernel⟩
def w46205 : WordWitness 11 := ⟨801403912978, 9, 1, 10, 18032007876461091, by decide +kernel⟩
def w46206 : WordWitness 11 := ⟨801403912993, 9, 0, 10, 18032007876461093, by decide +kernel⟩
def w46207 : WordWitness 11 := ⟨801415251303, 9, 6, 10, 18032025058427409, by decide +kernel⟩
def w46208 : WordWitness 11 := ⟨801415308374, 9, 5, 10, 18032025057378838, by decide +kernel⟩
def w46209 : WordWitness 11 := ⟨801416234343, 9, 6, 10, 18032025060524553, by decide +kernel⟩
def w46210 : WordWitness 11 := ⟨801416352854, 9, 5, 10, 18032025059475982, by decide +kernel⟩
def w46211 : WordWitness 11 := ⟨801416365925, 9, 4, 10, 18032025060786212, by decide +kernel⟩
def w46212 : WordWitness 11 := ⟨801416377940, 9, 3, 10, 18032025060655620, by decide +kernel⟩
def w46213 : WordWitness 11 := ⟨801417274455, 9, 6, 10, 18032025064178195, by decide +kernel⟩
def w46214 : WordWitness 11 := ⟨801417274469, 9, 4, 10, 18032025063677971, by decide +kernel⟩
def w46215 : WordWitness 11 := ⟨801417274471, 9, 6, 10, 18032025064710163, by decide +kernel⟩
def w46216 : WordWitness 11 := ⟨801417275205, 9, 4, 10, 18032025063981571, by decide +kernel⟩
def w46217 : WordWitness 11 := ⟨801417356615, 9, 6, 10, 18032025063934468, by decide +kernel⟩
def w46218 : WordWitness 11 := ⟨801417357125, 9, 4, 10, 18032025064966660, by decide +kernel⟩
def w46219 : WordWitness 11 := ⟨801417483809, 9, 0, 10, 18032025063672353, by decide +kernel⟩
def w46220 : WordWitness 11 := ⟨801417684260, 9, 3, 10, 18032025064849552, by decide +kernel⟩
def w46221 : WordWitness 11 := ⟨801418602290, 9, 1, 10, 18032025073238532, by decide +kernel⟩
def w46222 : WordWitness 11 := ⟨801419567414, 9, 5, 10, 18032025088823827, by decide +kernel⟩
def w46223 : WordWitness 11 := ⟨801419567415, 9, 6, 10, 18032025088950803, by decide +kernel⟩
def w46224 : WordWitness 11 := ⟨801419567975, 9, 6, 10, 18032025089872404, by decide +kernel⟩
def w46225 : WordWitness 11 := ⟨801419571494, 9, 5, 10, 18032025088821795, by decide +kernel⟩
def w46226 : WordWitness 11 := ⟨801419571815, 9, 6, 10, 18032025089870372, by decide +kernel⟩
def w46227 : WordWitness 11 := ⟨801419698484, 9, 3, 10, 18032025088837667, by decide +kernel⟩
def w46228 : WordWitness 11 := ⟨801419702564, 9, 3, 10, 18032025088839699, by decide +kernel⟩
def w46229 : WordWitness 11 := ⟨801419719442, 9, 1, 10, 18032025090015235, by decide +kernel⟩
def w46230 : WordWitness 11 := ⟨801419719457, 9, 0, 10, 18032025090015237, by decide +kernel⟩
def w46231 : WordWitness 11 := ⟨801420546629, 9, 4, 10, 18032025122378259, by decide +kernel⟩
def w46232 : WordWitness 11 := ⟨801420690194, 9, 1, 10, 18032025122390563, by decide +kernel⟩
def w46233 : WordWitness 11 := ⟨801420690209, 9, 0, 10, 18032025122390565, by decide +kernel⟩
def w46234 : WordWitness 11 := ⟨801421469268, 9, 3, 10, 18032025189534209, by decide +kernel⟩
def w46235 : WordWitness 11 := ⟨801421529925, 9, 4, 10, 18032025189548579, by decide +kernel⟩
def w46236 : WordWitness 11 := ⟨801421530708, 9, 3, 10, 18032025189565953, by decide +kernel⟩
def w46237 : WordWitness 11 := ⟨801421538390, 9, 5, 10, 18032025189564964, by decide +kernel⟩
def w46238 : WordWitness 11 := ⟨801421595206, 9, 5, 10, 18032025189621779, by decide +kernel⟩
def w46239 : WordWitness 11 := ⟨801421664566, 9, 5, 10, 18032025189748755, by decide +kernel⟩
def w46240 : WordWitness 11 := ⟨801421668646, 9, 5, 10, 18032025189746723, by decide +kernel⟩
def w46241 : WordWitness 11 := ⟨801421678113, 9, 0, 10, 18032025189763585, by decide +kernel⟩
def w46242 : WordWitness 11 := ⟨801421678115, 9, 2, 10, 18032025189763588, by decide +kernel⟩
def w46243 : WordWitness 11 := ⟨801421678130, 9, 1, 10, 18032025189765636, by decide +kernel⟩
def w46244 : WordWitness 11 := ⟨801421734180, 9, 3, 10, 18032025190007059, by decide +kernel⟩
def w46245 : WordWitness 11 := ⟨801421796116, 9, 3, 10, 18032025190533134, by decide +kernel⟩
def w46246 : WordWitness 11 := ⟨801421799749, 9, 4, 10, 18032025190535690, by decide +kernel⟩
def w46247 : WordWitness 11 := ⟨801421804819, 9, 2, 10, 18032025190539842, by decide +kernel⟩
def w46248 : WordWitness 11 := ⟨801421808180, 9, 3, 10, 18032025190547620, by decide +kernel⟩
def w46249 : WordWitness 12 := ⟨2309108822, 7, 5, 7, 17763984753188, by decide +kernel⟩
def w46250 : WordWitness 12 := ⟨2309165637, 7, 4, 7, 17901423690259, by decide +kernel⟩
def w46251 : WordWitness 12 := ⟨2309170262, 7, 5, 7, 17901423706644, by decide +kernel⟩
def w46252 : WordWitness 12 := ⟨2558267973, 7, 4, 8, 2341871840726614545, by decide +kernel⟩
def w46253 : WordWitness 12 := ⟨2585867350, 7, 5, 8, 17729625014819, by decide +kernel⟩
def w46254 : WordWitness 12 := ⟨2586913656, 7, 7, 8, 2340035756032003, by decide +kernel⟩
def w46255 : WordWitness 12 := ⟨2587121272, 7, 7, 8, 17867199234592, by decide +kernel⟩
def w46256 : WordWitness 12 := ⟨2722457481, 7, 8, 9, 171933975056, by decide +kernel⟩
def w46257 : WordWitness 12 := ⟨2739234697, 7, 8, 9, 309372928544, by decide +kernel⟩
def w46258 : WordWitness 12 := ⟨2746574729, 7, 8, 9, 703996814704640, by decide +kernel⟩
def w46259 : WordWitness 12 := ⟨2844242501, 7, 4, 9, 2339795237863952, by decide +kernel⟩
def w46260 : WordWitness 12 := ⟨2989844361, 7, 8, 10, 70403239198980, by decide +kernel⟩
def w46261 : WordWitness 12 := ⟨3007670153, 7, 8, 10, 140771983376928, by decide +kernel⟩
def w46262 : WordWitness 12 := ⟨3076866618, 7, 9, 10, 2252074692657684, by decide +kernel⟩
def w46263 : WordWitness 12 := ⟨3155309654, 7, 5, 10, 36929516944438084133, by decide +kernel⟩
def w46264 : WordWitness 12 := ⟨3160752938, 7, 9, 10, 38046409789464920612, by decide +kernel⟩
def w46265 : WordWitness 12 := ⟨3162989882, 7, 9, 10, 41505174440859681024, by decide +kernel⟩
def w46266 : WordWitness 12 := ⟨3240851610, 7, 9, 11, 38368592256827393, by decide +kernel⟩
def w46267 : WordWitness 12 := ⟨3241326437, 7, 4, 11, 38350965577891846, by decide +kernel⟩
def w46268 : WordWitness 12 := ⟨3241326473, 7, 8, 11, 38351000070782982, by decide +kernel⟩
def w46269 : WordWitness 12 := ⟨3241432699, 7, 10, 11, 38280596833714722, by decide +kernel⟩
def w46270 : WordWitness 12 := ⟨3327406378, 7, 9, 11, 1152921642045817379, by decide +kernel⟩
def w46271 : WordWitness 12 := ⟨3327406379, 7, 10, 11, 1152991873351041571, by decide +kernel⟩
def w46272 : WordWitness 12 := ⟨3327406761, 7, 8, 11, 1152939234231861796, by decide +kernel⟩
def w46273 : WordWitness 12 := ⟨3345302074, 7, 9, 11, 2305843284092666388, by decide +kernel⟩
def w46274 : WordWitness 12 := ⟨3345302314, 7, 9, 11, 2305843146653712932, by decide +kernel⟩
def w46275 : WordWitness 12 := ⟨3350401605, 7, 4, 11, 2308235546515735059, by decide +kernel⟩
def w46276 : WordWitness 12 := ⟨3409204856, 7, 7, 11, 36893628885042741792, by decide +kernel⟩
def w46277 : WordWitness 12 := ⟨3409274761, 7, 8, 11, 36893628919402479872, by decide +kernel⟩
def w46278 : WordWitness 12 := ⟨3411288378, 7, 9, 11, 36894051372250432019, by decide +kernel⟩
def w46279 : WordWitness 12 := ⟨3413529642, 7, 9, 11, 36895740084672807440, by decide +kernel⟩
def w46280 : WordWitness 12 := ⟨27846062661, 8, 4, 5, 36931768744252801558, by decide +kernel⟩
def w46281 : WordWitness 12 := ⟨36451848773, 8, 4, 7, 39199471894255370771, by decide +kernel⟩
def w46282 : WordWitness 12 := ⟨36945605718, 8, 5, 7, 17763984753187, by decide +kernel⟩
def w46283 : WordWitness 12 := ⟨36946650198, 8, 5, 7, 17901423706643, by decide +kernel⟩
def w46284 : WordWitness 12 := ⟨40931308630, 8, 5, 8, 2322203051835940, by decide +kernel⟩
def w46285 : WordWitness 12 := ⟨40932287574, 8, 5, 8, 2341871840726630929, by decide +kernel⟩
def w46286 : WordWitness 12 := ⟨41376044664, 8, 7, 8, 17729760281124, by decide +kernel⟩
def w46287 : WordWitness 12 := ⟨41391773304, 8, 7, 8, 17867199234580, by decide +kernel⟩
def w46288 : WordWitness 12 := ⟨43541424009, 8, 8, 9, 171933975076, by decide +kernel⟩
def w46289 : WordWitness 12 := ⟨43683755094, 8, 5, 9, 36929587450621215266, by decide +kernel⟩
def w46290 : WordWitness 12 := ⟨43952526377, 8, 8, 9, 38046550664929100304, by decide +kernel⟩
def w46291 : WordWitness 12 := ⟨45507940933, 8, 4, 9, 2341889432912658961, by decide +kernel⟩
def w46292 : WordWitness 12 := ⟨47801788297, 8, 8, 10, 70403239198979, by decide +kernel⟩
def w46293 : WordWitness 12 := ⟨47836391305, 8, 8, 10, 70403239199268, by decide +kernel⟩
def w46294 : WordWitness 12 := ⟨47837509786, 8, 9, 10, 87995425243396, by decide +kernel⟩
def w46295 : WordWitness 12 := ⟨49229865274, 8, 9, 10, 2252074692657683, by decide +kernel⟩
def w46296 : WordWitness 12 := ⟨49268012118, 8, 5, 10, 2269701371609632, by decide +kernel⟩
def w46297 : WordWitness 12 := ⟨50485408854, 8, 5, 10, 36929517356754944545, by decide +kernel⟩
def w46298 : WordWitness 12 := ⟨50486453334, 8, 5, 10, 36929517356754944530, by decide +kernel⟩
def w46299 : WordWitness 12 := ⟨50572046634, 8, 9, 10, 38046409789464920611, by decide +kernel⟩
def w46300 : WordWitness 12 := ⟨51845027451, 8, 10, 11, 38280596833714725, by decide +kernel⟩
def w46301 : WordWitness 12 := ⟨51846145929, 8, 8, 11, 36028831513985553, by decide +kernel⟩
def w46302 : WordWitness 12 := ⟨51869484901, 8, 4, 11, 36046698577936386, by decide +kernel⟩
def w46303 : WordWitness 12 := ⟨53276647738, 8, 9, 11, 1152921814516629507, by decide +kernel⟩
def w46304 : WordWitness 12 := ⟨53276684858, 8, 9, 11, 1161999381978677252, by decide +kernel⟩
def w46305 : WordWitness 12 := ⟨53276685098, 8, 9, 11, 1162069613283901444, by decide +kernel⟩
def w46306 : WordWitness 12 := ⟨53524832570, 8, 9, 11, 2305843284092666387, by decide +kernel⟩
def w46307 : WordWitness 12 := ⟨53524836650, 8, 9, 11, 2305843146653712931, by decide +kernel⟩
def w46308 : WordWitness 12 := ⟨53562978885, 8, 4, 11, 2305860910771601940, by decide +kernel⟩
def w46309 : WordWitness 12 := ⟨53605381206, 8, 5, 11, 2308165177771573795, by decide +kernel⟩
def w46310 : WordWitness 12 := ⟨53811163435, 8, 10, 11, 4611756387306848515, by decide +kernel⟩
def w46311 : WordWitness 12 := ⟨53811167802, 8, 9, 11, 4611686293440578068, by decide +kernel⟩
def w46312 : WordWitness 12 := ⟨53811167803, 8, 10, 11, 4611826756051026452, by decide +kernel⟩
def w46313 : WordWitness 12 := ⟨53811168043, 8, 10, 11, 4611756387306848804, by decide +kernel⟩
def w46314 : WordWitness 12 := ⟨54529382008, 8, 7, 11, 36893558516298564132, by decide +kernel⟩
def w46315 : WordWitness 12 := ⟨54529451913, 8, 8, 11, 36893558550658302212, by decide +kernel⟩
def w46316 : WordWitness 12 := ⟨188046791729, 9, 0, 1, 41505244534725952034, by decide +kernel⟩
def w46317 : WordWitness 12 := ⟨361343977891, 9, 2, 4, 2341889707790565905, by decide +kernel⟩
def w46318 : WordWitness 12 := ⟨361473993907, 9, 2, 4, 38046550424546181648, by decide +kernel⟩
def w46319 : WordWitness 12 := ⟨361760324786, 9, 1, 4, 39199419426934882848, by decide +kernel⟩
def w46320 : WordWitness 12 := ⟨371390626337, 9, 0, 4, 9148383554977793, by decide +kernel⟩
def w46321 : WordWitness 12 := ⟨434926880690, 9, 1, 5, 2340070115787296, by decide +kernel⟩
def w46322 : WordWitness 12 := ⟨444742316324, 9, 3, 5, 41505737115935179027, by decide +kernel⟩
def w46323 : WordWitness 12 := ⟨444742320914, 9, 1, 5, 41505737115935179299, by decide +kernel⟩
def w46324 : WordWitness 12 := ⟨444742320929, 9, 0, 5, 41505737115935179301, by decide +kernel⟩
def w46325 : WordWitness 12 := ⟨508219239361, 9, 0, 6, 36929587725500170784, by decide +kernel⟩
def w46326 : WordWitness 12 := ⟨508219333153, 9, 0, 6, 9165666369159713, by decide +kernel⟩
def w46327 : WordWitness 12 := ⟨508346014260, 9, 3, 6, 41505755017224667168, by decide +kernel⟩
def w46328 : WordWitness 12 := ⟨510222016820, 9, 3, 6, 38055434580906737699, by decide +kernel⟩
def w46329 : WordWitness 12 := ⟨510222017349, 9, 4, 6, 38055434580906738212, by decide +kernel⟩
def w46330 : WordWitness 12 := ⟨517982634292, 9, 3, 6, 36929605077301198882, by decide +kernel⟩
def w46331 : WordWitness 12 := ⟨518009541682, 9, 1, 6, 38055416885774664228, by decide +kernel⟩
def w46332 : WordWitness 12 := ⟨581644194629, 9, 4, 7, 38046480020905394723, by decide +kernel⟩
def w46333 : WordWitness 12 := ⟨581644689939, 9, 2, 7, 38055434581040955395, by decide +kernel⟩
def w46334 : WordWitness 12 := ⟨581644689972, 9, 3, 7, 38055434581040955428, by decide +kernel⟩
def w46335 : WordWitness 12 := ⟨582975894614, 9, 5, 7, 36931768744385987109, by decide +kernel⟩
def w46336 : WordWitness 12 := ⟨583228535894, 9, 5, 7, 39199401525511209507, by decide +kernel⟩
def w46337 : WordWitness 12 := ⟨591140754245, 9, 4, 7, 36929605077166981666, by decide +kernel⟩
def w46338 : WordWitness 12 := ⟨591149754290, 9, 1, 7, 2340069982618144, by decide +kernel⟩
def w46339 : WordWitness 12 := ⟨591157248292, 9, 3, 7, 2344282244958388241, by decide +kernel⟩
def w46340 : WordWitness 12 := ⟨591571272466, 9, 1, 7, 38055416885640446499, by decide +kernel⟩
def w46341 : WordWitness 12 := ⟨591571272481, 9, 0, 7, 38055416885640446501, by decide +kernel⟩
def w46342 : WordWitness 12 := ⟨654820717601, 9, 0, 8, 703721936797745, by decide +kernel⟩
def w46343 : WordWitness 12 := ⟨654828052788, 9, 3, 8, 38046480055265132579, by decide +kernel⟩
def w46344 : WordWitness 12 := ⟨654828053317, 9, 4, 8, 38046480055265133092, by decide +kernel⟩
def w46345 : WordWitness 12 := ⟨654911284037, 9, 4, 8, 36931768778745709093, by decide +kernel⟩
def w46346 : WordWitness 12 := ⟨654911285812, 9, 3, 8, 36931769191062568993, by decide +kernel⟩
def w46347 : WordWitness 12 := ⟨654911289892, 9, 3, 8, 36931769191062568978, by decide +kernel⟩
def w46348 : WordWitness 12 := ⟨654927074117, 9, 4, 8, 39199401559870931491, by decide +kernel⟩
def w46349 : WordWitness 12 := ⟨656242980199, 9, 6, 8, 41505244568951472387, by decide +kernel⟩
def w46350 : WordWitness 12 := ⟨662260114754, 9, 1, 8, 2341889673297674770, by decide +kernel⟩
def w46351 : WordWitness 12 := ⟨662303046834, 9, 1, 8, 39199419392441991712, by decide +kernel⟩
def w46352 : WordWitness 12 := ⟨662320942258, 9, 1, 8, 41505262401789903104, by decide +kernel⟩
def w46353 : WordWitness 12 := ⟨696266483011, 9, 2, 9, 36931768881691771425, by decide +kernel⟩
def w46354 : WordWitness 12 := ⟨698940081511, 9, 6, 9, 36929587450622263842, by decide +kernel⟩
def w46355 : WordWitness 12 := ⟨728121028900, 9, 3, 9, 17626681065747, by decide +kernel⟩
def w46356 : WordWitness 12 := ⟨728121033265, 9, 0, 9, 17626681066006, by decide +kernel⟩
def w46357 : WordWitness 12 := ⟨728121520659, 9, 2, 9, 38046497647451176963, by decide +kernel⟩
def w46358 : WordWitness 12 := ⟨728121520692, 9, 3, 9, 38046497647451176996, by decide +kernel⟩
def w46359 : WordWitness 12 := ⟨728121520965, 9, 4, 9, 38046568016195355168, by decide +kernel⟩
def w46360 : WordWitness 12 := ⟨728126722612, 9, 3, 9, 36931786370931752997, by decide +kernel⟩
def w46361 : WordWitness 12 := ⟨728127054934, 9, 5, 9, 2341889432912675345, by decide +kernel⟩
def w46362 : WordWitness 12 := ⟨728127709492, 9, 3, 9, 39199419152056975395, by decide +kernel⟩
def w46363 : WordWitness 12 := ⟨728209953622, 9, 5, 9, 41505262161136468227, by decide +kernel⟩
def w46364 : WordWitness 12 := ⟨728209962343, 9, 6, 9, 41505262161137516804, by decide +kernel⟩
def w46365 : WordWitness 12 := ⟨728837080423, 9, 6, 9, 9095160186028579, by decide +kernel⟩
def w46366 : WordWitness 12 := ⟨728839247480, 9, 7, 9, 9095160320246308, by decide +kernel⟩
def w46367 : WordWitness 12 := ⟨765382260890, 9, 9, 10, 87995425243684, by decide +kernel⟩
def w46368 : WordWitness 12 := ⟨796840510010, 9, 9, 10, 9007508627669524, by decide +kernel⟩
def w46369 : WordWitness 12 := ⟨796840510226, 9, 1, 10, 9007233749762595, by decide +kernel⟩
def w46370 : WordWitness 12 := ⟨796840510241, 9, 0, 10, 9007233749762597, by decide +kernel⟩
def w46371 : WordWitness 12 := ⟨796840510250, 9, 9, 10, 9007371188716068, by decide +kernel⟩
def w46372 : WordWitness 12 := ⟨797288121703, 9, 6, 10, 9024928880804387, by decide +kernel⟩
def w46373 : WordWitness 12 := ⟨797290288760, 9, 7, 10, 9024929015022116, by decide +kernel⟩
def w46374 : WordWitness 12 := ⟨807759271544, 9, 7, 10, 36929516944573350437, by decide +kernel⟩
def w46375 : WordWitness 12 := ⟨807760275847, 9, 6, 10, 36929534845995974705, by decide +kernel⟩
def w46376 : WordWitness 12 := ⟨807766541671, 9, 6, 10, 36929517356755993121, by decide +kernel⟩
def w46377 : WordWitness 12 := ⟨807783253351, 9, 6, 10, 36929517356755993106, by decide +kernel⟩
def w46378 : WordWitness 12 := ⟨809190891834, 9, 9, 10, 38046409961935732739, by decide +kernel⟩
def w46379 : WordWitness 12 := ⟨809190924819, 9, 2, 10, 38046427416145952771, by decide +kernel⟩
def w46380 : WordWitness 12 := ⟨809190924852, 9, 3, 10, 38046427416145952804, by decide +kernel⟩
def w46381 : WordWitness 12 := ⟨809190925125, 9, 4, 10, 38046427553584906784, by decide +kernel⟩
def w46382 : WordWitness 12 := ⟨809439083041, 9, 0, 10, 39199331568950723105, by decide +kernel⟩
def w46383 : WordWitness 12 := ⟨809477218612, 9, 3, 10, 39199348920751751203, by decide +kernel⟩
def w46384 : WordWitness 12 := ⟨809725407524, 9, 3, 10, 41505174165981774099, by decide +kernel⟩
def w46385 : WordWitness 12 := ⟨809725412114, 9, 1, 10, 41505174165981774371, by decide +kernel⟩
def w46386 : WordWitness 12 := ⟨809725412129, 9, 0, 10, 41505174165981774373, by decide +kernel⟩
def w46387 : WordWitness 12 := ⟨809763030375, 9, 6, 10, 41505192067271246368, by decide +kernel⟩
def w46388 : WordWitness 12 := ⟨829520439177, 9, 8, 11, 36028831513985573, by decide +kernel⟩
def w46389 : WordWitness 12 := ⟨829536508027, 9, 10, 11, 38298498390556721, by decide +kernel⟩
def w46390 : WordWitness 12 := ⟨829636761211, 9, 10, 11, 38281009150575137, by decide +kernel⟩
def w46391 : WordWitness 12 := ⟨829904148091, 9, 10, 11, 38281009150575122, by decide +kernel⟩
def w46392 : WordWitness 12 := ⟨852426891572, 9, 3, 11, 1152939268726849571, by decide +kernel⟩
def w46393 : WordWitness 12 := ⟨852426892101, 9, 4, 11, 1152939268726850084, by decide +kernel⟩
def w46394 : WordWitness 12 := ⟨852426961194, 9, 9, 11, 1162069613283901443, by decide +kernel⟩
def w46395 : WordWitness 12 := ⟨852426963489, 9, 0, 11, 1162069888161808385, by decide +kernel⟩
def w46396 : WordWitness 12 := ⟨857007592261, 9, 4, 11, 2305860773332648483, by decide +kernel⟩
def w46397 : WordWitness 12 := ⟨857007600726, 9, 5, 11, 2305860773332664868, by decide +kernel⟩
def w46398 : WordWitness 12 := ⟨860978688299, 9, 10, 11, 4611756387306848803, by decide +kernel⟩
def w46399 : WordWitness 12 := ⟨860979147809, 9, 0, 11, 4612389706004447281, by decide +kernel⟩
def w46400 : WordWitness 12 := ⟨872435509129, 9, 8, 11, 36893558550658302211, by decide +kernel⟩
def w46401 : WordWitness 12 := ⟨872435849334, 9, 5, 11, 36893576417722236931, by decide +kernel⟩
def w46402 : WordWitness 12 := ⟨873901728581, 9, 4, 11, 36895757711351743012, by decide +kernel⟩
def w46403 : WordWitness 12 := ⟨873901728854, 9, 5, 11, 36895757711351759376, by decide +kernel⟩
def w46404 : WordWitness 12 := ⟨874436252722, 9, 1, 11, 36902495381168865828, by decide +kernel⟩
def w46405 : WordWitness 12 := ⟨874464228438, 9, 5, 11, 36902513076298859043, by decide +kernel⟩
def w46406 : WordWitness 12 := ⟨874464363879, 9, 6, 11, 36902513076299907620, by decide +kernel⟩

end RamseyC11.CliqueProfiles.TrianglePathBank
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group48_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w634, none, none, some w11, none, none,
  some w26, some w2, some w285, none, some w793, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w6991, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7845, some w1310, some w14, some w1249, none, some w1067,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, none, some w1273, some w124, some w88,
  none, none, none, some w1173, some w319, none, none, none, some w16, some w7434, none, none,
  none, none, some w201, some w82, some w582, some w266, none, some w1451, none, none, none, none,
  none, some w239, some w86, some w9312, some w1288, some w1359, none, none, none, none, none, none,
  some w7355, some w90, none, none, none, none, none, none, none, none, none, some w7926,
  some w113, none, none, none, none, none, none, none, none, none, some w9351, some w114,
  none, none, none, none, none, none, none, none, none, some w9375, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group48_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983069505, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982995045, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729123905, 17825307185, 23211909921, 27793175105, 0, 36946732353,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22588918179, 0,
  0, 0, 40926265875, 45507552275, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 0, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946657893, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937190, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946657895, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390712440, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776108425, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group48_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558975007, group48_pathWords0, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group48_pathWords0.checked 17901558975007 = true from checked_of_cells (cells := group48_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w823, none, some w431, none, none, some w13, none, none,
  some w26, some w2, some w824, none, some w793, none, none, some w12, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w31140, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w25833, some w130, some w1501, some w14, none, none, some w1286,
  some w80, some w449, none, none, none, some w51, some w15, some w1845, some w1387, some w1273, some w85, some w88,
  none, none, none, some w1173, none, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w582, some w266, none, some w1451, none, none, none, none,
  none, some w239, some w86, some w28091, some w1288, some w1359, none, none, none, none, none, none,
  some w27393, some w90, none, none, none, none, none, none, none, none, none, some w28092,
  some w113, none, none, none, none, none, none, none, none, none, some w28758, some w114,
  none, none, none, none, none, none, none, none, none, some w29288, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17248, some w829, none,
  some w6399, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, some w1685, none, none, none,
  none, none, none, none, none, none, some w2204
]
private def group48_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 361760323105, 0, 517983196705, 0, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 517982995810, 0,
  0, 728121033490, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983179365, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008065, 15729124673, 18162939425, 23211909921, 0, 0, 36946859553,
  40926266145, 45507564593, 0, 0, 0, 18630613554, 23211909906, 27793175570, 32373949794,
  36946658658, 40926266130, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 0, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946842213, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373948710, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946842215, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41393661560, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43823294345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1135183714, 1450744370, 0,
  2023371794, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371077
]⟩

private def group48_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558975023, group48_pathWords1, 3, [1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group48_pathWords1.checked 17901558975023 = true from checked_of_cells (cells := group48_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, none, none, none, none, none,
  some w26, some w2, some w698, some w600, some w793, none, none, some w50, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w72, none, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w4642, none, none, none,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1572, some w1067,
  none, some w1037, none, none, none, some w51, some w15, none, some w1270, some w1273, some w124, some w88,
  none, none, none, some w1173, none, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w352, some w266, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w159, some w5837, none, none, none, none, none, none, none, none, none, some w200,
  some w7407, none, none, none, none, none, none, none, none, none, some w234, some w6513,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, some w5514
]
private def group48_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987860, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373941569, 36946732353,
  0, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946650708, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373936726, 36946658598, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390723687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844221972
]⟩

private def group48_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558975119, group48_pathWords2, 3, [2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group48_pathWords2.checked 17901558975119 = true from checked_of_cells (cells := group48_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w529, some w8040, none, none, some w5635, none, none,
  some w26, some w2, some w136, some w600, some w6992, none, none, some w50, none, none, none, some w476,
  some w6974, none, none, none, none, some w4664, none, none, none, none, some w27, some w109,
  some w1699, none, none, some w580, none, none, none, none, none, some w31, some w833, none,
  none, some w7027, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w340, some w14, none, some w1572, some w18731,
  some w13112, some w8645, none, none, some w1478, some w359, some w15, none, some w1270, some w18725, some w124, some w88,
  none, none, none, none, none, none, none, none, some w7944, some w176, none, none,
  none, none, some w201, some w82, some w352, some w4599, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w2339, some w13111, some w9412, none, none, none, none, none, none,
  some w1420, some w2759, none, none, none, none, none, none, none, none, none, some w1645,
  some w2896, none, none, none, none, none, none, none, none, none, some w1768, some w3292,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829
]
private def group48_pathWords3 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690801985, 517983065665, 0, 0,
  728120971825, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517982996050, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 352529648035, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987620, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 728120955685, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18916942625, 23211909921, 0, 32373941569, 36946728513,
  40926204465, 45507560737, 0, 0, 15729124370, 18916942610, 23211909906, 0, 32373937234,
  36946658898, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926204435, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946650468, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946711653, 40926188325, 45507559717, 0, 0, 0,
  0, 0, 0, 32373940550, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370
]⟩

private def group48_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558981263, group48_pathWords3, 3, [1, 4]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group48_pathWords3.checked 17901558981263 = true from checked_of_cells (cells := group48_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, none, none, some w11, none, none,
  none, some w2, none, some w661, none, none, none, none, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  none, some w6207, none, some w667, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5619, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w6887, some w139, some w14, none, some w1690, some w4359,
  some w79, some w41, none, none, some w436, some w51, some w15, some w4145, some w1413, some w3842, none, some w1132,
  none, none, none, some w2742, none, some w2885, none, none, some w16, some w6531, none, none,
  none, none, some w73, some w22, some w895, some w407, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w284, none, none, none, none, none, none, none, none,
  some w479, some w23, some w8582, some w2903, none, none, none, none, none, none, none, some w6138,
  some w35, none, none, none, none, none, none, none, none, none, some w6500, some w37,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, none, some w5480, some w2656,
  none, none, none, none, none, some w14853, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  none, some w2166, none, none, none, none, none, none, none, none, none, some w11185
]
private def group48_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 444690797890, 0, 0,
  0, 0, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  0, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146599030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729108049, 18630613553, 23211909921, 0, 32373941329, 36946736721,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373937474,
  36946663026, 0, 45507563826, 0, 0, 0, 18541414819, 0, 27131349411,
  0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946736724, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650981, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940566, 36946650198, 41390785142, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070289, 1115200049, 0, 0, 0,
  0, 0, 2844206161, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2736088868
]⟩

private def group48_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038551, group48_pathWords4, 3, [0, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group48_pathWords4.checked 17901559038551 = true from checked_of_cells (cells := group48_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, some w499, none, none, none, none,
  some w26, some w2, none, some w600, none, some w549, none, some w50, none, none, none, some w476,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w4404,
  none, some w97, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4647, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w2533, some w14, some w2493, some w1572, none,
  some w1299, some w1037, none, none, none, some w51, some w15, none, some w1270, none, some w124, some w88,
  none, none, none, none, some w767, none, none, none, some w123, some w176, none, none,
  none, none, some w5802, some w82, some w352, some w407, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w159, some w90, some w774, some w943, none, none, none, none, none, none, none, some w5557,
  some w113, none, none, none, none, none, none, none, none, none, some w6154, some w114,
  none, none, none, none, none, none, none, none, none, some w6957, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w12649
]
private def group48_pathWords5 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434455028500,
  0, 591146415700, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146537590, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18563504689, 23211909921, 27153439281, 32373941569, 0,
  41391973697, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 22138168084,
  27793175060, 32373936724, 36946736724, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658599, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390723704, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2736018038
]⟩

private def group48_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038607, group48_pathWords5, 3, [3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group48_pathWords5.checked 17901559038607 = true from checked_of_cells (cells := group48_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, some w182, some w1558, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w1952,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, some w97, none, some w2570, none, none, none, none, none, some w4, none, some w5082,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w4202, none, none, none, none,
  none, none, none, none, none, none, some w4430, none, none, none, none, none,
  none, none, none, none, none, some w4434, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w139, some w14, none, none, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w2741, some w6100, some w277, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2291, some w7376, some w3544, some w1506, none, none, none, none,
  none, some w87, some w21, some w284, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w5568, none, none, none, none, none, none, none, none, none, some w140, some w5288,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w515, some w14625, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2527
]
private def group48_pathWords6 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 434906896945, 517983061345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 297982724515, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 591146415700, 0, 728116696660, 0, 0, 0, 0, 0,
  444690797125, 0, 591146676805, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146669095, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662253683320, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700454283145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613553, 23211909921, 0, 0, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 17740302755, 23104817571, 27181681059,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937748, 36946667300, 40921929300, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650981, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390855207, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43778392696,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371044, 2267223636, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309169511
]⟩

private def group48_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559039511, group48_pathWords6, 3, [3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords6.checked 17901559039511 = true from checked_of_cells (cells := group48_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w8001, some w3, none, none, some w634, some w499, none, none, none, none,
  some w26, some w2, some w698, some w636, some w793, some w549, none, some w50, none, none, none, none,
  some w609, some w458, none, none, none, some w8092, none, none, none, none, some w27, none,
  some w72, some w97, none, none, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w6562, none, none, none, none,
  none, none, none, none, none, none, some w7006, none, none, none, none, none,
  none, none, none, none, none, some w7011, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w1067,
  some w1299, some w13259, none, none, none, some w51, some w15, none, none, some w1273, some w124, some w88,
  none, none, none, some w1967, some w767, none, none, none, some w10270, some w93, none, none,
  none, none, some w201, some w82, some w582, some w266, some w343, some w1451, none, none, none, none,
  none, some w239, some w86, some w284, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w7953, none, none, none, none, none, none, none, none, none, some w337, some w7418,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4979
]
private def group48_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 251665737025, 298089816865, 0, 0, 517983069505, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 434886056050, 517982995810, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 434884807075, 0,
  0, 0, 728116909075, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591146538535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251594360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420859785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36946732353,
  41391973697, 45507306817, 0, 0, 0, 18630613554, 23211909906, 0, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18625300899, 22567946659, 0,
  0, 0, 40922141715, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 41390601812, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41390724647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43776303736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844205381
]⟩

private def group48_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559040527, group48_pathWords7, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group48_pathWords7.checked 17901559040527 = true from checked_of_cells (cells := group48_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, some w499, none, none, none, none,
  some w26, some w2, some w136, some w636, none, some w549, none, some w50, none, none, none, none,
  some w4397, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, some w833, some w1176,
  none, some w7513, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, some w9317,
  some w1299, none, none, none, some w1478, some w359, some w15, some w6455, none, some w10235, some w124, some w88,
  none, none, none, none, some w767, some w6108, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w2677, some w2545, some w929, none, none, none, none, none, none,
  some w1420, some w90, some w774, some w5051, none, none, none, none, none, none, none, some w1645,
  some w113, none, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1686
]
private def group48_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 370460297635, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 591146415685, 0, 728116696165, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 36946736705,
  41391973697, 0, 0, 0, 15729124370, 18916942610, 23211909906, 26864162930, 0,
  36946658930, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 26862913955,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946736709, 41390601797, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 40921928790, 45507293510, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309169477
]⟩

private def group48_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559046671, group48_pathWords8, 3, [1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group48_pathWords8.checked 17901559046671 = true from checked_of_cells (cells := group48_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w84, none, some w31655, none, none, none, none,
  some w26, some w2, none, some w83, none, some w31637, none, some w50, none, none, none, some w476,
  none, some w30533, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, some w4032, none, some w580, none, none, none, none, none, some w31, none, some w694,
  none, none, none, none, none, none, none, none, some w34, some w4201, none, some w32996,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w139, some w202, some w2075, some w1572, none,
  some w28737, some w19318, none, none, none, some w51, some w203, some w692, some w1270, none, some w124, some w88,
  none, none, none, none, some w26342, none, none, none, some w123, some w6188, none, none,
  none, none, some w201, some w82, some w352, some w7378, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w2601, some w1948, some w30047, none, none, none, none, none, none,
  some w159, some w90, some w28569, some w30046, none, none, none, none, none, none, none, some w5275,
  some w113, none, none, none, none, none, none, none, none, none, some w5281, some w114,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3375, none, some w312,
  none, none, none, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w17761,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17760
]
private def group48_pathWords9 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434991899425, 0, 591147657025, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434991899410, 0, 591146546770,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 434350033315, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 591146407540, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 591147386725, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591146407030, 0, 728118669910, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 18630613553, 22675039009, 27186993713, 32373941569, 0,
  41391843137, 45507433009, 0, 0, 0, 18630613554, 22675038994, 27186993714, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22033172899, 0,
  0, 0, 40926265635, 45507432979, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946728564, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946659173, 41391572837, 45507416869, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 40923902550, 45507416662, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1200202514, 0, 1737073426,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2735887988, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735887478
]⟩

private def group48_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559235215, group48_pathWords9, 3, [1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 44
  validPaths := (show group48_pathWords9.checked 17901559235215 = true from checked_of_cells (cells := group48_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w84, none, none, none, some w11, none, none,
  none, some w2, none, some w83, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  none, some w4032, none, none, none, none, none, none, none, some w4, none, some w127,
  none, none, none, none, none, none, none, none, some w5, some w4201, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5231, some w6440, some w139, some w202, some w2075, none, none,
  some w79, some w41, none, none, some w17, some w51, some w203, some w692, none, none, none, none,
  none, none, none, some w522, none, some w8486, none, none, some w16, some w6188, none, none,
  none, none, some w73, some w22, some w352, some w7378, some w7401, none, none, none, none, none,
  none, some w146, some w21, some w1066, some w896, none, none, none, none, none, none, none,
  some w159, some w23, some w8581, none, none, none, none, none, none, none, none, some w5275,
  some w35, none, none, none, none, none, none, none, none, none, some w5281, some w37,
  none, none, none, none, none, none, none, none, none, some w6510, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w8381, some w472, none, some w2661, none, none,
  none, none, none, none, none, some w1787, none, some w631, none, none, none, none,
  none, none, none, none, none, some w2143
]
private def group48_pathWords10 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434991899425, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 434991899410, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  0, 591146407540, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 591146403685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146407030, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10007124529, 15729116449, 18630613553, 22675039009, 27186993713, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 22675038994, 27186993714, 0,
  0, 0, 0, 0, 0, 0, 17807411619, 0, 27150223779,
  0, 0, 40926265875, 45507432979, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 36946728564, 41390593652, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 36946724709, 41390589797, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 41390593142, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650439, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593144, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774199689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1379571828, 1737073444, 0, 2309165652, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 0, 2309165637, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309165654
]⟩

private def group48_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559235223, group48_pathWords10, 3, [3, 4, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords10.checked 17901559235223 = true from checked_of_cells (cells := group48_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w658, some w740, some w3, some w11647, some w84, some w634, none, none, some w4867, none, none,
  some w26, some w2, some w698, some w83, some w793, none, none, some w50, none, none, none, none,
  some w8007, none, none, none, none, some w741, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, none, some w252,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w186, none, none, none, none,
  none, none, none, none, none, none, some w429, none, none, none, none, none,
  none, none, none, none, none, some w530, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w202, some w2075, none, some w1067,
  some w6147, some w4831, none, none, some w3142, some w51, some w203, some w692, none, some w1273, some w124, some w88,
  none, none, none, some w1173, none, some w8483, none, none, some w2895, some w93, none, none,
  none, none, some w201, some w82, some w582, some w266, none, some w1451, none, none, none, none,
  none, some w239, some w86, some w4358, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, some w9411, none, none, none, none, none, none, none, some w2502,
  some w2024, none, none, none, none, none, none, none, none, none, some w2546, some w1769,
  none, none, none, none, none, none, none, none, none, some w2300, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2380, none,
  none, none, none, some w4325, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w10060
]
private def group48_pathWords11 : PathTable 10 := ⟨#[
  0, 164625947185, 251665864225, 298089816865, 369965500225, 434991899425, 517983069505, 0, 0,
  728118944305, 0, 0, 251665994770, 298089816850, 361107130210, 434991899410, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 0, 369925523875, 0, 0,
  0, 0, 728118944275, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591146411845, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146411335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249559160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700388296585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 22675039009, 27186993713, 0, 36946732353,
  40924176945, 45507434017, 0, 0, 15729116514, 18630613554, 22675038994, 27186993714, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 26328140195,
  0, 0, 40924176915, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 0, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946732869, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45507416870, 0, 0,
  0, 0, 0, 0, 0, 36946732359, 41390597447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391903864, 43774268536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43795171209, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1417189938, 0,
  0, 0, 0, 2844213554, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2735892293
]⟩

private def group48_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559237135, group48_pathWords11, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group48_pathWords11.checked 17901559237135 = true from checked_of_cells (cells := group48_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w274, some w14, some w302, some w1572, none,
  none, some w1037, none, none, some w1477, some w273, some w15, some w303, some w1270, none, some w124, some w88,
  none, none, none, some w11258, none, none, none, none, some w123, some w176, none, none,
  none, none, some w1582, some w82, some w352, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, some w3166, none, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, some w7760, none, some w2485,
  none, some w149, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569
]
private def group48_pathWords12 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18648507169, 23211909921, 27238441761, 32373941569, 0,
  0, 45507564081, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 17487595939, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23498207764,
  27793175060, 32373936724, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41391572342, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 628660785, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428
]⟩

private def group48_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559497359, group48_pathWords12, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group48_pathWords12.checked 17901559497359 = true from checked_of_cells (cells := group48_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w19448, some w634, some w19687, none, none, none, none,
  some w26, some w2, some w698, none, some w793, some w19683, none, some w50, none, none, none, some w19356,
  some w609, some w19447, none, none, none, some w56, none, none, none, none, some w27, some w782,
  some w72, some w5080, none, some w19988, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w34, some w906, none, some w19983,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17987, some w14893, some w274, some w14, some w302, none, some w1067,
  some w18964, some w19325, none, none, some w1477, some w273, some w15, some w303, none, some w1273, some w124, some w88,
  none, none, none, some w1173, none, none, none, none, some w123, some w15504, none, none,
  none, none, some w1582, some w82, some w582, some w266, some w18888, some w19324, none, none, none, none,
  none, some w239, some w86, some w6483, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, some w18885, some w19322, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569
]
private def group48_pathWords13 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 421889865025, 517983069505, 591147726145, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 591146538850,
  0, 728121033010, 0, 0, 0, 279816145315, 361086028195, 421248076195, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  517982987860, 591146411860, 0, 728120042260, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728119907110, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10292337201, 15729120801, 18648507169, 23211909921, 27238441761, 0, 36946732353,
  41391912257, 45507502641, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926265635, 45507502611, 0, 0, 0, 0, 23498207764,
  27793175060, 32373941844, 36946650708, 40925274900, 45507502612, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650741, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40925139750, 45507494182, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428
]⟩

private def group48_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559499279, group48_pathWords13, 3, [3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group48_pathWords13.checked 17901559499279 = true from checked_of_cells (cells := group48_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w6980, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  some w72, some w5080, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w185, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, none,
  some w79, some w41, none, none, some w17, some w273, some w15, some w303, none, none, none, none,
  none, none, none, some w10115, some w319, some w8484, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, some w582, some w266, some w10289, none, none, none, none, none,
  none, some w87, some w21, some w6483, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  some w3806, some w149, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w3510, some w472, none, none, none, none,
  none, none, none, none, none, some w11080
]
private def group48_pathWords14 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 422072326705, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  517982987860, 591146411860, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 0, 0, 0, 0, 0, 17823140259, 22588918179, 26379520419,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 32373941844, 36946650708, 41390597972, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650741, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 1468637985, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1468637988, 1737073444, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1648007285
]⟩

private def group48_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559499287, group48_pathWords14, 3, [0, 3, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group48_pathWords14.checked 17901559499287 = true from checked_of_cells (cells := group48_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w5606, some w59, some w4650, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, none, none, some w4663, none, none, none, none, none, some w4, none, none,
  none, some w18, none, none, none, none, none, none, some w5, some w185, none, some w4442,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, none, some w188,
  some w6948, some w4185, none, none, some w17, some w273, some w15, some w303, some w254, some w6934, none, some w4627,
  none, none, none, none, none, none, none, none, some w16, some w333, none, none,
  none, none, some w432, some w22, none, none, some w6148, some w165, none, none, none, none,
  none, some w87, some w21, none, some w160, some w475, none, none, none, none, none, none,
  some w96, some w23, some w5565, some w5301, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2485,
  none, some w149, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w1051,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3960
]
private def group48_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 428045980705, 517983327265, 591151977505, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 0, 728120045860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 728119910710, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 0, 36946990113,
  41396163617, 45507502881, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 32373957954,
  36946998594, 0, 45507502866, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 0, 40925278500, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40925143350, 45507494454, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1165531697, 0, 1737073441, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2844222244, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2735883638
]⟩

private def group48_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559501335, group48_pathWords15, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group48_pathWords15.checked 17901559501335 = true from checked_of_cells (cells := group48_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w782,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, some w6932,
  some w1299, none, none, none, some w1477, some w273, some w15, some w303, none, some w5558, some w124, some w88,
  none, none, none, none, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w1552,
  some w113, none, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2242, none, some w312,
  none, some w894, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, some w5494, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866
]
private def group48_pathWords16 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 36946736449,
  41391973697, 0, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 0,
  36946658674, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1165531698, 0, 1737073426,
  0, 2271559986, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 2309171028, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126
]⟩

private def group48_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559562767, group48_pathWords16, 3, [1, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group48_pathWords16.checked 17901559562767 = true from checked_of_cells (cells := group48_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w627, none, some w485, some w13, none, none,
  some w26, some w2, some w824, none, some w624, none, some w527, some w12, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w5086, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2668, none, none,
  some w80, some w2764, none, none, none, some w51, some w15, some w1845, some w1619, none, some w85, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w8609, none, none, none, none, none, none,
  some w232, some w90, some w11521, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2163, some w2664, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group48_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508219267105, 0, 662303045665,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 0, 508216715650, 0,
  662251595650, 728121033490, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662298593125, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27182929953, 0, 0,
  40926266145, 43827755041, 0, 0, 0, 18630613554, 23211909906, 27793175570, 31763704194,
  0, 40926266130, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 43823302501, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41393662070, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2557891633, 2844222785, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group48_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167279, group48_pathWords17, 3, [0, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group48_pathWords17.checked 17901563167279 = true from checked_of_cells (cells := group48_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, some w443, none, none, none,
  some w26, some w2, none, some w600, some w624, none, some w527, some w50, none, none, none, some w476,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, some w109,
  some w4846, none, some w62, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w5353, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w2598, none,
  none, some w1037, none, none, none, some w51, some w15, some w1224, some w1270, none, some w124, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w282, none, none, none, none, none, none, none,
  some w159, some w90, none, some w1055, none, none, none, none, none, none, none, some w200,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, some w1685, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group48_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508190892820, 0, 662249698900, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662251579510, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 31761930801, 0,
  0, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group48_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167375, group48_pathWords18, 3, [3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group48_pathWords18.checked 17901563167375 = true from checked_of_cells (cells := group48_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w477, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w3708, none, some w3724, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w4036, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w2252, some w4341, none,
  some w1905, some w141, none, none, none, some w51, some w15, some w1224, some w851, none, some w124, some w142,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w684, some w4824, none, none, none, none,
  none, some w239, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1389, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w12459, none, none,
  none, none, some w1615, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6068, some w25671,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4127
]
private def group48_pathWords19 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508209758740, 0, 662320939540, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662318426230, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27793175873, 31763109921, 0,
  41395058721, 45507564321, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32373953554,
  0, 40926265650, 45507564306, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40926261780, 43845648916, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501986151, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1094018946, 0, 0,
  0, 0, 2557891346, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891348, 2843874132, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2740195977
]⟩

private def group48_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563167503, group48_pathWords19, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords19.checked 17901563167503 = true from checked_of_cells (cells := group48_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w443, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w527, some w50, none, none, none, none,
  some w609, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, some w62, none, none, none, none, none, none, some w31, some w4638, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w5354, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6092, some w2803, some w14, none, none, some w1067,
  none, some w1204, none, none, none, some w51, some w15, some w1224, none, some w1273, some w124, some w88,
  none, none, none, some w1173, none, some w755, none, none, some w123, some w5872, none, none,
  none, none, some w6101, some w82, some w5538, some w266, some w584, some w1451, none, none, none, none,
  none, some w6900, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w5849, some w114,
  none, none, none, none, none, none, none, none, none, some w5287, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1231
]
private def group48_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361086028195, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 507487334725, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662251594375, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15728796993, 18625370673, 23211909921, 0, 0, 36946732353,
  0, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 27180304803,
  0, 0, 40926265635, 45502321683, 0, 0, 0, 0, 23128023828,
  27793175060, 31717958420, 36946650708, 41392043604, 45507552020, 0, 0, 0, 0,
  0, 26450997573, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724648, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776303753, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735892361
]⟩

private def group48_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563169295, group48_pathWords20, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 13
  validPaths := (show group48_pathWords20.checked 17901563169295 = true from checked_of_cells (cells := group48_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, some w443, none, none, none,
  some w26, some w2, some w136, none, some w624, none, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w833, none,
  some w1101, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, some w130, some w340, some w14, none, none, none,
  some w9357, some w1204, none, none, some w1478, some w359, some w15, some w1224, some w15073, none, some w124, some w88,
  none, none, none, none, some w12818, some w755, some w12901, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, some w2339, some w2547, some w2126, none, none, none, none, none, none,
  some w1420, some w90, none, some w1055, none, none, none, none, none, none, none, some w1645,
  some w113, some w10355, none, none, none, none, none, none, none, none, some w1768, some w114,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3257, some w829, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w4535, none, none, none, some w14713, none,
  none, none, none, none, none, none, none, none, some w7280
]
private def group48_pathWords21 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 362514326290, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 662249698885, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 15729124673, 18916942625, 23211909921, 0, 0, 0,
  41392043585, 43797407041, 0, 0, 15729124370, 18916942610, 23211909906, 27180378498, 31743781250,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 23153772963, 27180304803,
  31743707555, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946711653, 41392043589, 43774408261, 0, 0, 0,
  0, 0, 0, 32373940550, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41391572327, 45502108775, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450713876, 0, 0, 0, 2587002724, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586973285
]⟩

private def group48_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563175439, group48_pathWords21, 3, [1, 3, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group48_pathWords21.checked 17901563175439 = true from checked_of_cells (cells := group48_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, some w6533, some w3, none, none, none, some w499, some w443, none, none, none,
  some w26, some w2, none, some w636, some w624, some w549, some w527, some w50, none, none, none, none,
  none, some w458, some w417, none, none, some w6596, none, none, none, none, some w27, none,
  none, some w97, some w62, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w5628, none, none, none, none, none,
  none, none, none, none, none, some w5912, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, none,
  some w1299, some w11613, none, none, none, some w51, some w15, some w1224, none, none, some w124, some w88,
  none, none, none, some w1419, some w767, some w755, none, none, some w8569, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, some w326, none, none, none, none,
  none, some w239, some w86, some w284, some w282, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w8598,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w3135
]
private def group48_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 251660821825, 298089816865, 0, 0, 0, 591147787585, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508216715650, 591146538610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 434884807075, 508216641955,
  0, 0, 728038265875, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662251595560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420878985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 0,
  41391973697, 45502391617, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 18630216099, 22567946659, 27180304803,
  0, 0, 40843498515, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41390606181, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43776304936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843874390
]⟩

private def group48_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563232783, group48_pathWords22, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group48_pathWords22.checked 17901563232783 = true from checked_of_cells (cells := group48_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w3861, none, some w3, none, none, none, none, some w443, some w4662, none, none,
  some w26, some w2, none, none, some w624, some w473, some w527, some w50, none, none, none, none,
  none, none, some w417, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, some w1191, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w3441, some w457,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w3440, none, none, none, none, none,
  none, none, none, none, none, some w3887, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w1902,
  some w6490, some w1204, none, none, none, some w51, some w15, some w1224, none, none, some w1091, some w88,
  none, none, none, none, none, some w755, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, none, none, some w1921, some w2399, none, none, none, none,
  none, some w239, some w86, none, some w5284, some w739, none, none, none, none, none, none,
  some w232, some w90, some w761, some w4620, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w4825,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489, none, none, some w3135, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group48_pathWords23 : PathTable 10 := ⟨#[
  0, 174386013505, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  728034141505, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 591152960530,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 728031786580, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662356235350, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662354346280, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 702064890505,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 36947060033,
  40839374145, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27180378498, 0,
  0, 41397146642, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 40837019220, 45502133844, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41397264709, 45507354949, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40922911830, 43880944726, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43879055656,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 0, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group48_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563298319, group48_pathWords23, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords23.checked 17901563298319 = true from checked_of_cells (cells := group48_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w8018, some w624, none, some w527, some w50, none, none, none, none,
  none, some w4633, some w417, none, none, some w56, none, none, none, none, some w27, some w782,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, some w6230,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w130, some w274, some w14, some w302, none, none,
  some w18967, some w1204, none, none, some w1477, some w273, some w15, some w303, some w10162, none, some w124, some w88,
  none, none, none, none, none, some w755, some w11345, none, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w2025, some w1055, none, none, none, none, none, none, none, some w1552,
  some w113, some w8630, none, none, none, none, none, none, none, none, some w1745, some w114,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5489, none, none, some w3135, none, none, none, none,
  none, none, none, none, none, some w12721
]
private def group48_pathWords24 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 443792206210, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 443792132515, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 728033740150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 15729124673, 18648507169, 23211909921, 27238441761, 0, 0,
  41392043329, 43797407041, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31475345794,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27180304803,
  31475272099, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390606166, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 45502108759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2015564886, 0, 0, 2843874390, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2843874391
]⟩

private def group48_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901563691535, group48_pathWords24, 3, [5, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group48_pathWords24.checked 17901563691535 = true from checked_of_cells (cells := group48_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, some w354, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, none, some w2842, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1572, none,
  some w1727, some w1037, none, none, none, some w51, some w15, none, some w1270, none, some w124, some w771,
  none, none, none, none, none, none, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, none, some w1116, some w3294, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, none, some w679, none, none, none, none, none, none, none, some w200,
  some w657, some w1184, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1498, none, none,
  none, none, some w398, some w7298, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w3132, some w9185,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group48_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  662372242450, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 0, 662372241940, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373941569, 0,
  41398265121, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  0, 40926265650, 43896951826, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 0, 40926257940, 43896951316, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40854701415, 45503030631, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164411666, 0, 0,
  0, 0, 2557891602, 2843939922, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2843939412, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group48_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901567361679, group48_pathWords25, 3, [1, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords25.checked 17901567361679 = true from checked_of_cells (cells := group48_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, some w132, none, some w13428, none, none, none,
  some w26, some w2, none, some w600, some w131, none, some w13423, some w50, none, none, none, some w476,
  none, none, some w11685, none, none, some w56, none, none, none, none, some w27, some w109,
  some w3186, none, some w3439, some w580, none, none, none, none, none, some w31, none, none,
  some w650, none, none, none, none, none, none, none, some w34, none, some w3198, none,
  none, none, none, none, none, none, none, some w39, none, some w15772, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w245, some w1344, none,
  none, some w1037, none, none, none, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, none, none, some w26661, none, none, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, some w4814, some w1542, none, none, none, none, none, none,
  some w159, some w90, some w1873, some w29965, none, none, none, none, none, none, none, some w200,
  some w18856, some w29964, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, some w3132, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w17645
]
private def group48_pathWords26 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 508224447265, 0, 662269491265,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 508224447250, 0,
  662251796050, 728121033010, 0, 0, 0, 279800416675, 0, 0, 508183218595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  508183161220, 0, 662249498500, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249490550, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728065320295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  0, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27146881443,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 41390737253, 43789879141, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 41391573110, 45504082518, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 40870552935, 45504079207, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 2557891092, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2554409558
]⟩

private def group48_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575750287, group48_pathWords26, 3, [3, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group48_pathWords26.checked 17901575750287 = true from checked_of_cells (cells := group48_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w132, none, none, none, none, none,
  some w26, some w2, some w698, none, some w131, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w2455, none,
  some w2226, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w2464, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2966, some w3386, some w139, some w14, some w245, some w1344, some w1067,
  some w11519, some w10359, none, none, none, some w51, some w15, some w258, some w708, some w1273, some w124, some w88,
  none, none, none, some w1173, some w12817, none, some w11350, none, some w123, some w3298, none, none,
  none, none, some w201, some w82, some w582, some w266, some w4609, some w1451, none, none, none, none,
  none, some w239, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, some w1873, none, none, none, none, none, none, none, none, some w268,
  some w113, some w9405, none, none, none, none, none, none, none, none, some w3165, some w114,
  none, none, none, none, none, none, none, none, none, some w3171, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w10029, none, none, none, none, none, none, none,
  none, none, some w14712
]
private def group48_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508224447265, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 508224447250, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 507363629125, 0, 662249568325, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662249559175, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10289191473, 15728924193, 18630613553, 23211909921, 27188110113, 31764027953, 36946732353,
  41391913025, 45504356913, 0, 0, 0, 18630613554, 23211909906, 27188110098, 31764027954,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 23120349603, 0,
  31710284195, 0, 40926265635, 45504356883, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 41390598020, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41391573110, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45504082535, 0,
  0, 0, 0, 0, 0, 0, 0, 41390597448, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774268553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 2554409575, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586993992
]⟩

private def group48_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575752207, group48_pathWords27, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group48_pathWords27.checked 17901575752207 = true from checked_of_cells (cells := group48_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w1489, some w3300, some w3, some w6537, none, some w132, some w499, none, some w4440, none, none,
  some w26, some w2, none, some w636, some w131, some w549, none, some w50, none, none, none, none,
  some w5056, some w458, none, none, none, some w3330, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  some w650, some w6231, none, none, none, none, none, none, some w34, none, some w1513, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w1494, none, none, none, none, none,
  none, none, none, none, none, some w1562, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w245, some w1344, none,
  some w6145, some w4830, none, none, some w6093, some w51, some w15, some w258, some w708, none, some w124, some w88,
  none, none, none, none, some w767, some w7324, none, none, some w5025, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w284, some w2080, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w2395, some w1794,
  none, none, none, none, none, none, none, none, none, some w2027, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, none, some w3648, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w11190
]
private def group48_pathWords28 : PathTable 10 := ⟨#[
  0, 169202981425, 251662788385, 298089816865, 371283630145, 0, 508224447265, 591147787585, 0,
  728069730865, 0, 0, 251665994770, 298089816850, 0, 434886056050, 508224447250, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 371281136035, 434884807075, 0,
  0, 0, 728069730835, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662265169765, 728065320805, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662249636950, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249629000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700389414025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27188110113, 31764027953, 0,
  40874963505, 45504358177, 0, 0, 15728924274, 18630613554, 23211909906, 27188110098, 31764027954,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27683752355,
  0, 0, 40874963475, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 41390602309, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391973704, 43774338376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43796288649, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 0, 2736019058, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2737275990
]⟩

private def group48_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901575815695, group48_pathWords28, 3, [1, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group48_pathWords28.checked 17901575815695 = true from checked_of_cells (cells := group48_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, some w6573, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w7007, some w50, none, none, none, none,
  some w609, none, some w6989, none, none, some w56, none, none, none, none, some w27, none,
  some w699, none, some w757, none, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w34, none, some w813, none,
  none, none, none, none, none, none, none, some w39, none, some w6599, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w10135, some w275, some w1067,
  none, some w19097, none, none, none, some w51, some w15, none, some w289, some w1273, some w124, some w88,
  none, none, none, some w8471, none, some w9225, none, none, some w123, some w93, none, none,
  none, none, some w201, some w986, some w2148, some w266, some w6946, some w11623, none, none, none, none,
  none, some w239, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, some w4612, some w9407, none, none, none, none, none, none, none, some w268,
  some w7394, some w10362, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1008,
  none, none, some w6051, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685
]
private def group48_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 662270608705,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  662251603810, 728121033010, 0, 0, 0, 0, 361086028195, 0, 507364346275,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508292641300, 0, 662249568340, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728085115495, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 26368116033, 31768290081, 36946732353,
  0, 43795318081, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488513443, 0, 26328009123,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946650708, 41391913044, 45505454868, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41390725238, 45505319718, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40890348135, 45505319527, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1166648097, 0, 0, 1985518129,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284
]⟩

private def group48_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592529423, group48_pathWords29, 3, [0, 3, 6]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group48_pathWords29.checked 17901592529423 = true from checked_of_cells (cells := group48_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w19538, none, none, some w11, none, none,
  none, some w2, some w136, none, some w19537, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, some w211, none,
  some w32046, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w32045, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25789, none, some w18128, some w14, none, some w275, none,
  none, none, none, none, none, some w18127, some w15, none, some w289, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, none, some w956, none, none, none, none, none, none, none,
  none, none, some w21, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2958, none, some w1008,
  some w23776, none, some w24112, none, none, none, none, none, none, some w2064, some w829, none,
  some w9120, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w14532, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group48_pathWords30 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 507972789025, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 507972789010, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 662249432965, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249432455, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9770146353, 0, 18883388193, 23211909921, 0, 31768290081, 0,
  0, 0, 0, 0, 0, 18883388178, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  0, 31768290084, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609786417, 0, 1166648097, 1484145201, 0, 2018918961,
  0, 0, 0, 0, 0, 0, 1166648082, 1450744370, 0,
  1985518130, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1486500132, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group48_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592535575, group48_pathWords30, 2, [0, 1, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 23
  validPaths := (show group48_pathWords30.checked 17901592535575 = true from checked_of_cells (cells := group48_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w5887, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, some w4393,
  none, some w4840, none, none, none, some w56, none, none, none, none, some w27, some w2259,
  some w699, some w97, none, some w5102, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w813, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2967, some w3141, some w139, some w14, none, some w275, none,
  some w1299, some w7994, none, none, none, some w51, some w15, none, some w289, none, some w124, some w88,
  none, none, none, none, some w767, none, some w6462, none, some w123, some w2682, none, none,
  none, none, some w201, some w986, some w2148, some w407, some w7938, some w5299, none, none, none, none,
  none, some w239, some w86, some w284, none, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, some w6968, none, none, none, none, none, none, none, none, some w2897, some w114,
  none, none, none, none, none, none, none, none, none, some w2988, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2064, none, none,
  none, none, none, some w3816, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3054
]
private def group48_pathWords31 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 442979943745, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 279833840035, 0, 442939836835, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 442939119700,
  508292641300, 591146415700, 0, 728087601940, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662265157750, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575452721, 15728994081, 18630613553, 23211909921, 0, 31768290081, 0,
  41391973697, 45505475121, 0, 0, 0, 18630613554, 23211909906, 0, 31768290066,
  0, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 0,
  30622976419, 0, 40926265635, 45505475091, 0, 0, 0, 0, 23211909908,
  27256304148, 31768290068, 36946736724, 40892834580, 45505475092, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45505319719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390601816, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338441, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1166648082, 0, 0,
  0, 0, 0, 2844082482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844205844
]⟩

private def group48_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901592592911, group48_pathWords31, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords31.checked 17901592592911 = true from checked_of_cells (cells := group48_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, some w30972, none, none, none, none, none,
  some w26, some w2, none, some w600, some w30969, none, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  some w1698, none, none, some w580, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, none, some w342, none, some w26976, some w1572, none,
  none, none, none, none, none, some w349, none, some w26973, some w1270, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, some w1672, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w159, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w17200, none, some w7250,
  none, some w149, some w850, none, none, none, none, none, none, some w6044, none, some w312,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w17393, some w1685, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1865
]
private def group48_pathWords32 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 509115311425, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 509115307090, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  509115306580, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 0, 18631729953, 0, 28078974273, 32373941569, 0,
  0, 0, 0, 0, 0, 18631729938, 0, 28078969938, 32373937234,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 31819706900, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627612209, 0, 1164483121, 0, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 1164483122, 0, 1737073426,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1754935828, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371350
]⟩

private def group48_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626081935, group48_pathWords32, 2, [0, 1, 3, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group48_pathWords32.checked 17901626081935 = true from checked_of_cells (cells := group48_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w30821, some w499, some w32119, none, none, none,
  some w26, some w2, some w30279, some w636, none, some w549, some w32065, some w50, none, none, none, none,
  some w30272, some w458, some w30814, none, none, some w56, none, none, none, none, some w27, none,
  some w3869, some w97, some w3568, none, none, none, none, none, none, some w31, some w944, none,
  none, some w32970, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, some w1102, some w32964, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2965, some w130, some w342, some w14, none, none, none,
  some w1299, some w29248, none, none, some w1570, some w349, some w15, none, none, none, some w124, some w88,
  none, none, none, some w26112, some w767, none, none, none, some w123, some w93, none, none,
  none, none, some w1687, some w82, some w1672, some w407, some w343, some w30018, none, none, none, none,
  none, some w1816, some w86, some w284, some w28539, some w30017, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w28530, some w30007, none, none, none, none, none, none, none, none, some w1576, some w114,
  none, none, none, none, none, none, none, none, none, some w1525
]
private def group48_pathWords33 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 490609337665, 591147787585, 662271714625,
  0, 0, 0, 251665994770, 298089816850, 361107129970, 434886056050, 0, 591146538610,
  662251595890, 728121033010, 0, 0, 0, 0, 361087011235, 434884807075, 489967487395,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  489956148820, 591146415700, 662249637460, 0, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 728105103685, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 728103129895, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573000513, 15729124673, 18631729953, 23211909921, 0, 0, 0,
  41391973697, 43796424001, 0, 0, 15729054738, 18631729938, 23211909906, 0, 0,
  0, 40926265650, 45507564562, 0, 0, 0, 17489627555, 22567946659, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23229772308,
  27793175060, 31819706900, 36946736724, 41390601812, 45506568980, 0, 0, 0, 0,
  0, 28078973253, 32373940549, 36946650981, 40910336325, 45506568517, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 40908362535, 45506445607, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572328, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866633
]⟩

private def group48_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626147343, group48_pathWords33, 3, [9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group48_pathWords33.checked 17901626147343 = true from checked_of_cells (cells := group48_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19386, some w84, some w19529, none, none, some w11, none, none,
  none, some w2, some w19385, some w83, some w19528, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, some w127,
  some w32048, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w566, none, none, some w202, some w2075, some w18411, none,
  none, none, none, none, none, none, some w203, some w692, some w18412, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w671, some w21, none, none, none, none, none, none, none, none, none,
  some w96, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1813, none, none,
  some w1640, some w149, some w850, none, none, none, none, none, none, none, some w4310, some w312,
  some w2427, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w8398, some w1139, none, none, none, none, none,
  none, none, none, none, some w23964
]
private def group48_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362765984545, 434991899425, 499668067105, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362765984530, 434991899410, 499668067090, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 591146403685, 662249437285, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754417713, 0, 0, 22675039009, 27186993713, 31229254193, 0,
  0, 0, 0, 0, 0, 0, 22675038994, 27186993714, 31229254194,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 28078969413, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 611883569, 0, 0, 1451860769, 1737073441, 1988731681,
  0, 0, 0, 0, 0, 0, 0, 1451860754, 1737073426,
  1988731666, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1754935877, 2023371333, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1948494214
]⟩

private def group48_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901626343959, group48_pathWords34, 2, [0, 1, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group48_pathWords34.checked 17901626343959 = true from checked_of_cells (cells := group48_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, none, none, some w148, none, some w11, none, none,
  some w26, some w2, some w285, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w0, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w6580, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w1249, some w820, none,
  some w79, some w41, none, none, some w17, some w51, some w15, some w1035, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w6449, none, some w1166, some w324, some w16, some w93, none, none,
  none, none, some w787, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, none, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, some w9376, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w1760, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4550
]
private def group48_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 0, 0, 581519448625, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700417935205, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27793175105, 31763634737, 0,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211877395, 0,
  31763540387, 36344965539, 40926265875, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 43776120950, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737407845
]⟩

private def group48_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095843871, group48_pathWords35, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group48_pathWords35.checked 17902095843871 = true from checked_of_cells (cells := group48_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w344,
  none, none, none, some w4209, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w691, some w291, some w14, none, none, none,
  none, some w6518, none, none, some w436, some w51, some w15, none, some w1312, some w2753, some w124, some w88,
  none, none, none, some w134, none, none, some w1166, some w2499, some w123, some w93, none, none,
  none, none, some w787, some w82, some w895, none, none, some w474, none, none, none, none,
  none, some w400, some w86, none, none, some w588, none, none, none, none, none, none,
  some w479, some w90, none, none, none, none, none, none, none, none, none, some w662,
  some w113, some w838, none, none, none, none, none, none, none, none, some w711, some w2506,
  none, none, none, none, none, none, none, none, none, some w663, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11039, none, none, none,
  none, some w894, none, some w1641, none, none, none, none, none, none, none, some w1295,
  none, some w2166, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w3962
]
private def group48_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  0, 0, 0, 700776408340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43798525521, 0, 0, 15729124626, 18630613554, 23211909906, 0, 31763544722,
  36344773266, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 0,
  31763540387, 36344768931, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373940564, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32373940566, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711911, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391576696, 45402379896,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789936521, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 827750546, 0, 0, 0,
  0, 2271559986, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844222739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736871032
]⟩

private def group48_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095843919, group48_pathWords36, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords36.checked 17902095843919 = true from checked_of_cells (cells := group48_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, some w730, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w401, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w2775, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, none, none, none, some w950, some w1540, some w15, none, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w2666, none, some w1166, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w4153, some w1109, none, some w4382, none, none, none, none,
  none, some w992, some w86, none, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11054, some w829, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, none, none, none, none, some w10081,
  none, none, none, none, none, none, none, none, none, some w6434
]
private def group48_pathWords37 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361154255410, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 700776407365, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 13226113170, 17556871730, 23211909906, 0, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22572140835, 0,
  31763540387, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365549140, 36946712148, 0, 43798525460, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1163999890, 1450744370, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 0, 0, 0, 0, 2837648980, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221765
]⟩

private def group48_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844879, group48_pathWords37, 3, [1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords37.checked 17902095844879 = true from checked_of_cells (cells := group48_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w1629, none, some w1558, some w148, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, some w135, none, none, none, none, none, some w4, none, some w4410,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w4655, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w291, some w14, none, some w820, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, some w1693, none, none,
  none, none, none, some w134, some w6893, none, some w7352, some w324, some w16, some w92, none, none,
  none, none, some w73, some w22, some w4153, some w8530, none, some w1506, none, none, none, none,
  none, some w87, some w21, none, some w1709, some w1676, none, none, none, none, none, none,
  some w96, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w786,
  some w4117, none, none, none, none, some w17794, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9103, none, none, none, none, some w3383,
  none, none, none, none, none, none, none, none, none, some w4550
]
private def group48_pathWords38 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361375565665, 0, 517983061345, 581519448625, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690797125, 0, 581451813445, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700454283655, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630611505, 23211909921, 0, 31763634737, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36946666818, 0, 0, 0, 0, 0, 18630611475, 22592124435, 0,
  32365630995, 36344965539, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32365549140, 36340738340, 0, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164413217, 1450742321, 0, 0,
  0, 0, 2737407841, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1444129060, 0, 0, 0, 0, 2844221732, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2737407845
]⟩

private def group48_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095844887, group48_pathWords38, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords38.checked 17902095844887 = true from checked_of_cells (cells := group48_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, some w464, none, none,
  some w26, some w2, some w698, none, some w793, some w453, none, some w50, none, none, none, none,
  some w609, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, some w135, none, none, none, none, none, some w31, none, some w5074,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w6581, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, some w1067,
  none, none, none, none, some w950, some w51, some w15, none, some w1312, some w1273, some w124, some w88,
  none, none, none, some w134, none, none, some w7353, none, some w123, some w93, none, none,
  none, none, some w787, some w82, some w582, some w8531, none, some w1451, none, none, none, none,
  none, some w992, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group48_pathWords39 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581474857285, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700420860295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 36946732353,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544722,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 0,
  32365761555, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32373941844, 36342178580, 0, 45507552020, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group48_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095845903, group48_pathWords39, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group48_pathWords39.checked 17902095845903 = true from checked_of_cells (cells := group48_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w137, none, none, none, none, some w464, none, none,
  some w26, some w2, some w136, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, some w833, none,
  none, some w1680, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, none, some w340, some w14, none, none, none,
  none, some w29286, none, none, none, some w359, some w15, none, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w787, none, none, none, none, some w474, none, none, none, none,
  none, none, none, none, none, some w3069, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, some w786,
  some w4306, none, none, none, none, some w2664, none, none, none, some w3257, some w829, none,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6389, none, none, none, none, some w14767,
  none, none, none, none, none, none, none, none, none, some w25478
]
private def group48_pathWords40 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 362514326305, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 362514326290, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 700391650885, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 0, 18916942625, 23211909921, 0, 0, 0,
  0, 43798525505, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211877140,
  0, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 43798525509, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 1164413217, 1416071457, 0, 0,
  0, 0, 2844222785, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450742292, 0, 0, 0, 0, 2737407844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2837648485
]⟩

private def group48_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095852047, group48_pathWords40, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group48_pathWords40.checked 17902095852047 = true from checked_of_cells (cells := group48_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w464, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w4028, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w6885, some w291, some w14, none, none, none,
  some w1299, none, none, none, some w950, some w51, some w15, none, some w1312, none, some w124, some w88,
  none, none, none, some w134, some w767, none, some w1166, some w5018, some w123, some w5590, none, none,
  none, none, some w787, some w82, none, some w407, some w343, some w474, none, none, none, none,
  none, some w992, some w86, some w6476, none, some w929, none, none, none, none, none, none,
  some w1022, some w90, some w774, some w943, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w5859, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1866, none, some w1738, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group48_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580519138390, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15722833217, 18630611505, 23211909921, 0, 0, 0,
  41391973697, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22567946659, 0,
  31763540387, 36816966675, 40926265635, 45406901267, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36946736724, 41390601812, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36282446149, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776304937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2837648470, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group48_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095909391, group48_pathWords41, 3, [5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group48_pathWords41.checked 17902095909391 = true from checked_of_cells (cells := group48_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w473, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w3711, none, some w457,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4561, some w691, some w2117, some w14, none, none, some w5017,
  none, some w5589, none, none, some w950, some w51, some w15, some w5804, some w1312, none, some w1091, some w88,
  none, none, none, some w134, none, some w5531, some w1166, some w3990, some w123, some w93, none, none,
  none, none, some w4989, some w82, none, some w2294, none, some w2083, none, none, none, none,
  none, some w5253, some w86, some w3839, none, some w739, none, none, none, none, none, none,
  some w5000, some w90, some w761, some w1434, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w3686, none, none,
  none, none, none, none, none, none, none, none, none, some w5203, none, some w786,
  none, none, none, none, none, some w2664, none, none, none, some w17258, none, none,
  none, none, none, some w1418, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w3138
]
private def group48_pathWords42 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 591152960530,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 580803236950, 0, 728117679190, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11177256257, 13581641025, 18630289697, 23211909921, 0, 0, 36812842305,
  0, 45402776897, 0, 0, 13226113170, 18630613554, 23211909906, 27180365970, 31763544722,
  0, 41397146642, 45507564562, 0, 0, 0, 18630611475, 0, 27180308595,
  31763540387, 36810544755, 40926265635, 45507564563, 0, 0, 0, 0, 23206728212,
  27793175060, 0, 36810487380, 0, 45400421972, 0, 0, 0, 0,
  0, 27710267717, 32373940549, 36300202309, 0, 45507354949, 0, 0, 0,
  0, 0, 0, 31047423062, 36946711638, 40922911830, 45507351638, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43879055657, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 696739137, 0, 1164413217, 0, 0, 0,
  0, 0, 2844222785, 0, 0, 0, 1164393106, 0, 0,
  0, 0, 0, 2742440978, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844209684
]⟩

private def group48_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902095974927, group48_pathWords42, 3, [0, 1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group48_pathWords42.checked 17902095974927 = true from checked_of_cells (cells := group48_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, some w782,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w906, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4763, some w691, some w274, some w14, some w302, none, none,
  none, some w15398, none, none, some w1477, some w273, some w15, some w303, some w1312, some w6928, some w124, some w88,
  none, none, none, some w134, none, some w18325, some w1166, some w12980, some w123, some w93, none, none,
  none, none, some w1582, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, none, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, some w3166, some w2899, none, none, none, none, none, none, none, some w1552,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1745, some w5867,
  none, none, none, none, none, none, none, none, none, some w1602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w17211, none, none, none,
  none, some w894, none, some w2488, none, none, none, none, none, none, none, some w1295,
  none, some w5794, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w5502
]
private def group48_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 435815068180,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591147386230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004609, 13581641025, 18648507169, 23211909921, 27238441761, 0, 0,
  0, 43798525249, 0, 0, 15729120274, 18648507154, 23211909906, 27238441746, 31763544722,
  36326947474, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27737008547,
  31763540387, 36326943139, 40926265635, 45507564563, 0, 0, 0, 0, 23498207764,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 41391572342, 43774478166, 0, 0,
  0, 0, 0, 0, 0, 36946711639, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572344, 45402375544,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866889, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826636434, 0, 0, 0,
  0, 2271559986, 0, 2844218386, 0, 0, 0, 0, 0,
  0, 0, 2271559971, 0, 2844218387, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866680
]⟩

private def group48_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902096368143, group48_pathWords43, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group48_pathWords43.checked 17902096368143 = true from checked_of_cells (cells := group48_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w65, some w3299, some w3, none, none, none, none, some w443, some w464, none, none,
  some w26, some w2, none, none, some w624, some w453, some w527, some w50, none, none, none, none,
  none, none, some w417, some w279, none, some w3328, none, none, none, none, some w27, none,
  none, none, some w62, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w3572, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  none, some w1204, none, none, some w950, some w51, some w15, some w1224, some w1312, none, some w124, some w88,
  none, none, none, some w134, none, some w755, some w1166, none, some w3998, some w93, none, none,
  none, none, some w787, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w992, some w86, none, some w282, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, some w1055, none, none, none, none, none, none, none, some w904,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group48_pathWords44 : PathTable 10 := ⟨#[
  0, 153168078145, 251566449985, 298089816865, 0, 0, 0, 0, 662272697665,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519358610,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 508216641955,
  581519354275, 0, 726528316435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420880425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 13226113170, 18630613554, 23211909906, 27180378498, 31763544722,
  0, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 27180304803,
  31763540387, 0, 39333549075, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 41390606181, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group48_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902100038159, group48_pathWords44, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group48_pathWords44.checked 17902100038159 = true from checked_of_cells (cells := group48_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, some w31044, some w453, none, some w50, none, none, none, none,
  none, none, some w31041, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, some w944, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1102, some w32779, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1570, none, none, none, some w1312, some w27615, none, some w88,
  none, none, none, none, none, none, some w1166, some w27612, none, some w93, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w904,
  none, some w838, none, none, none, none, none, none, none, none, none, some w29716,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w23389, none, none, none,
  some w2427, some w894, none, some w4324, none, none, none, none, none, none, some w12547, some w1295,
  none, some w7300, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w9156
]
private def group48_pathWords45 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 517094849170, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 517094844835,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 509115310405, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 662265157255, 726438008455, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15729054738, 0, 0, 0, 31763544722,
  36058512018, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  31763540387, 36058507683, 0, 45507564563, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 45402375528,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632338, 0, 0, 0,
  1988731666, 2271559986, 0, 2844152850, 0, 0, 0, 0, 0,
  0, 2019901731, 2271559971, 0, 2844152851, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736866664
]⟩

private def group48_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902162952719, group48_pathWords45, 2, [1, 2, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group48_pathWords45.checked 17902162952719 = true from checked_of_cells (cells := group48_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, none, some w579, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, none, none, some w3888, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w446, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w116, some w14, some w6114, some w1572, none,
  none, some w5863, none, none, some w613, some w121, some w15, some w5811, some w1270, none, some w124, some w88,
  none, none, none, some w4984, none, none, none, none, some w123, some w176, none, none,
  none, none, some w656, some w82, some w352, none, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w159, some w90, none, none, none, none, none, none, none, none, none, some w200,
  some w113, some w795, none, none, none, none, none, none, none, none, some w234, some w1368,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w5762, none, some w2525,
  none, some w149, none, none, none, none, none, none, none, some w2959, none, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w7782
]
private def group48_pathWords46 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  0, 702637560850, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 0, 0, 702637560340, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630611745, 23211909921, 27792713025, 32373941569, 0,
  0, 43914847521, 0, 0, 15442793490, 18630611730, 23211909906, 27792708690, 32373937234,
  0, 40926265650, 45507564562, 0, 0, 0, 17487526035, 0, 0,
  0, 0, 40926265635, 45507564051, 0, 0, 0, 0, 23211880980,
  27793175060, 32373936724, 0, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 45417125496,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 627542321, 0, 1164413233, 0, 1737073441, 0,
  0, 0, 0, 0, 0, 0, 1164413234, 0, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737044500
]⟩

private def group48_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17902632714895, group48_pathWords46, 3, [0, 1, 3, 5]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords46.checked 17902632714895 = true from checked_of_cells (cells := group48_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w70, none, none, none, none,
  some w26, some w2, some w698, none, some w793, some w69, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, none, some w931,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w1278, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, some w320, some w1818,
  none, some w13181, none, none, none, some w51, some w15, none, some w328, some w903, some w124, some w88,
  none, none, none, some w1173, some w6895, none, some w3279, some w12985, some w123, some w93, none, none,
  none, none, some w201, some w82, some w582, some w266, none, some w1451, none, none, none, none,
  none, some w239, some w86, some w6929, some w1288, some w1359, none, none, none, none, none, none,
  some w232, some w90, none, some w1770, none, none, none, none, none, none, none, some w268,
  some w113, some w10328, none, none, none, none, none, none, none, none, some w337, some w11602,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w8387, none, none, none,
  none, some w14816, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w25543
]
private def group48_pathWords47 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 581519909665, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 581519909650,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581466040645, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700388297095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 31764095777, 36344994353,
  0, 43795319105, 0, 0, 0, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22708445715, 0,
  32367796755, 36341631395, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 0, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36341786949, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 43789883510, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 43795171719, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45433955960,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450742803,
  0, 0, 0, 0, 2839896595, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2839622245
]⟩

private def group48_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706458639, group48_pathWords47, 3, [2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group48_pathWords47.checked 17903706458639 = true from checked_of_cells (cells := group48_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w182, none, some w70, none, some w11, none, none,
  none, some w2, none, none, none, some w69, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w97, none, none, none, none, none, none, none, some w4, none, none,
  none, some w178, none, none, none, none, none, none, some w5, some w2309, none, some w3731,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w3094, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4133, some w4327, some w139, some w14, some w4994, some w320, some w5272,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w328, some w903, none, none,
  none, none, none, none, some w280, some w3656, none, some w3538, some w16, some w3688, none, none,
  none, none, some w73, some w22, none, some w407, some w343, none, none, none, none, none,
  none, some w87, some w21, some w3987, none, some w5580, none, none, none, none, none, none,
  some w96, some w23, none, some w5582, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w3684, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1917, none, some w5493, none, some w5791, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, none, some w2206, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w427
]
private def group48_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434906896945, 0, 581519909665, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 581519909650,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 580378072150, 0, 700389561430, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700389414040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10575190577, 15724799777, 18630613553, 23211909921, 27189080625, 31764095777, 36848431665,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 31764095762,
  36344994354, 0, 0, 0, 0, 0, 0, 23211885075, 27189080595,
  0, 36848431635, 40926265875, 45438366227, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36273629509, 0, 43774347589, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 0, 43796436054, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774338377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1699324705, 0,
  2303026977, 0, 2839897889, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 0, 2844206166, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2737067640
]⟩

private def group48_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903706522135, group48_pathWords48, 3, [0, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 13
  validPaths := (show group48_pathWords48.checked 17903706522135 = true from checked_of_cells (cells := group48_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w597, some w1651, some w3, some w5319, none, none, some w70, some w443, some w5099, none, none,
  some w26, some w2, none, none, some w624, some w69, some w527, some w50, none, none, none, none,
  some w4632, none, some w417, none, none, some w1547, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, some w6594, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w306, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w11332, some w320, some w1818,
  some w6937, some w5048, none, none, some w4767, some w51, some w15, some w1224, some w328, some w903, some w124, some w88,
  none, none, none, none, some w3146, some w7869, some w2289, none, some w4799, some w93, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w9396, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w2301, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w9118, none, none, some w11214, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group48_pathWords49 : PathTable 10 := ⟨#[
  0, 173783947825, 251596797985, 298089816865, 371382790465, 0, 0, 581519909665, 662272697665,
  727013884465, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 581519909650,
  662251595650, 728121033010, 0, 0, 0, 0, 371382634915, 0, 508216641955,
  0, 0, 727013884435, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 726943303525, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700390532425,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27785406785, 31764095777, 36344994353,
  39819117105, 45438367777, 0, 0, 15724799874, 18630613554, 23211909906, 27180378498, 31764095762,
  36344994354, 40926265650, 45507564562, 0, 0, 0, 0, 23211884835, 27785251235,
  31764087315, 0, 39819117075, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 45433915237, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43797407049, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1985255986, 0, 0, 2839897986, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group48_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17903710650895, group48_pathWords49, 3, [1, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group48_pathWords49.checked 17903710650895 = true from checked_of_cells (cells := group48_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w31378, none, some w32535, none, none,
  some w26, some w2, some w698, none, some w793, none, none, some w50, none, none, none, none,
  some w609, none, none, some w31371, none, some w56, none, none, none, none, some w27, none,
  some w72, some w689, none, some w3730, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, some w1170,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w32845, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w5520, some w14, none, some w27158, some w350,
  none, none, none, none, some w25910, some w51, some w15, some w1689, none, some w360, some w124, some w88,
  none, none, none, some w3387, none, some w1583, some w27157, none, some w123, some w93, none, none,
  none, none, some w26567, some w82, some w1332, some w3988, none, some w1451, none, none, none, none,
  none, some w239, some w86, some w5013, some w1288, some w1359, none, none, none, none, none, none,
  some w27357, some w90, none, some w4380, none, none, none, none, none, none, none, some w27961,
  some w113, some w29823, none, none, none, none, none, none, none, none, some w28369, some w29822,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w24398, none, some w5514,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group48_pathWords50 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 581468591425, 0,
  700725105985, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  581466085795, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 581525189140, 0, 700388444500, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 700637878390, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727260014200, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18681913905, 23211909921, 0, 31712777537, 36345324321,
  0, 0, 0, 0, 13226313570, 18630613554, 23211909906, 27792851250, 0,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 18681913875, 0, 27792851235,
  31710271907, 0, 40926265635, 45507564563, 0, 0, 0, 0, 24032715540,
  27793175060, 31769375252, 36345324308, 0, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36341627541, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32368759590, 36946711638, 0, 43776317558, 0, 0,
  0, 0, 0, 0, 0, 36863816295, 41391572327, 45453750887, 0,
  0, 0, 0, 0, 0, 0, 0, 40065246840, 45453747832,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2304123668, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group48_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853942287, group48_pathWords50, 3, [3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group48_pathWords50.checked 17905853942287 = true from checked_of_cells (cells := group48_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, none, some w8047, none, some w11, none, none,
  none, some w2, some w136, none, none, some w8046, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w172, none, none, none, none, none, none, none, some w4, some w211, some w13368,
  none, some w19852, none, none, none, none, none, none, some w5, none, none, some w301,
  none, none, none, none, none, none, none, some w6, none, some w13442, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1233, some w12904, some w350,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w12903, some w360, none, none,
  none, none, none, none, some w18232, some w368, some w18489, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w622, some w1284, none, none, none, none, none, none,
  none, some w87, some w21, some w871, none, some w29231, none, none, none, none, none, none,
  some w321, some w23, none, some w1377, none, none, none, none, none, none, none, some w376,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w23329, none, none,
  some w17339, none, none, some w751, none, none, none, none, none, none, some w829, none,
  none, some w24306, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w631
]
private def group48_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 0, 581504181025, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 581504181010,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 581525188900, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 581500484245, 0, 700386277525, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386269575, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27792851505, 31748367137, 36345324321,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 31748367122,
  36345324306, 0, 0, 0, 0, 0, 0, 24032723475, 27792851475,
  32368902675, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 31769375012, 36345324324, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 0, 43793152149, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 610638385, 0, 0, 1502045217, 0, 0,
  2271560241, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 2271582770, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2309165637
]⟩

private def group48_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905853948439, group48_pathWords51, 3, [0, 1, 4, 7]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group48_pathWords51.checked 17905853948439 = true from checked_of_cells (cells := group48_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w30693, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, none, some w527, some w50, none, none, none, some w30183,
  none, some w30687, some w417, none, none, some w56, none, none, none, none, some w27, some w4192,
  none, some w689, some w62, some w32862, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, some w32846,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4981, some w4983, some w139, some w14, none, some w27299, some w350,
  none, some w29846, none, none, none, some w51, some w15, some w1689, none, some w360, some w124, some w88,
  none, none, none, none, none, some w1583, some w27293, none, some w123, some w5049, none, none,
  none, none, some w201, some w82, some w1332, some w3988, some w28390, some w29845, none, none, none, none,
  none, some w239, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w28370, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w5041, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w24595, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w12663
]
private def group48_pathWords52 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444566508865, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 279851719075, 0, 444564003235, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444563958100,
  0, 581525189140, 662249698900, 727300186900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 727260014710, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861517361, 15725918241, 18630613553, 23211909921, 0, 32249648449, 36345324321,
  0, 45456261681, 0, 0, 0, 18630613554, 23211909906, 27792851250, 0,
  36345324306, 40926265650, 45507564562, 0, 0, 0, 0, 0, 27792851235,
  32247142819, 0, 40926265635, 45456261651, 0, 0, 0, 0, 23211909908,
  27793175060, 31769375252, 36345324308, 40105419540, 45456261652, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40065247350, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774408281, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2506588692, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737337945
]⟩

private def group48_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17905858134543, group48_pathWords52, 3, [3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group48_pathWords52.checked 17905858134543 = true from checked_of_cells (cells := group48_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, some w6223, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, some w5073, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, some w2007, none, none, none, none, none, some w31, none, some w846,
  none, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w39, none, some w1017, none, none,
  none, none, none, none, none, none, some w47, some w5101, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w4137, some w14, none, some w11342, none,
  some w1299, none, none, none, some w9199, some w51, some w15, none, some w1846, none, some w124, some w88,
  none, none, none, some w2743, some w11289, none, some w1817, none, some w123, some w93, none, none,
  none, none, some w8479, some w82, some w4580, some w1272, some w343, some w4619, none, none, none, none,
  none, some w8502, some w1402, some w6482, none, some w6529, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w10227,
  some w113, some w8623, none, none, none, none, none, none, none, none, some w9336, some w5593,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2109, none, none,
  none, none, none, some w3649, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9178
]
private def group48_pathWords53 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  700742985025, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  580378782115, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 700389561940, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 700637866375, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727548244600, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18632700465, 23211909921, 0, 30663075137, 0,
  41391973697, 0, 0, 0, 13226121330, 18630613554, 23211909906, 0, 32369885490,
  0, 40926265650, 45507564562, 0, 0, 0, 18632700435, 22567938467, 0,
  32369885475, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23245300500,
  27793175060, 30622258772, 36349555220, 41390601812, 43796436564, 0, 0, 0, 0,
  0, 28327424325, 31837069637, 36883804485, 0, 45473739077, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36881830695, 41391572327, 45471765287, 0,
  0, 0, 0, 0, 0, 0, 0, 40353477240, 45471765112,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 0, 0,
  0, 0, 0, 2841985330, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2842108692
]⟩

private def group48_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910148973071, group48_pathWords53, 3, [1, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group48_pathWords53.checked 17910148973071 = true from checked_of_cells (cells := group48_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w155,
  none, some w31355, none, none, none, none, none, none, none, some w4, none, some w68,
  none, none, none, none, none, none, none, none, some w5, some w185, none, some w32422,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, some w32421, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25777, some w26091, some w18104, some w14, some w302, some w1297, some w18601,
  some w79, some w41, none, none, some w17, some w18103, some w15, some w303, none, some w18600, none, none,
  none, none, none, none, none, some w26991, some w297, some w27999, some w16, some w29874, none, none,
  none, none, some w26536, some w22, some w27130, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, none, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, some w29230, none, none, none, none, none, none, none, some w286,
  some w35, some w1747, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w29105, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w23979, some w1140, none, some w3960, none, none, none, none,
  none, none, none, some w5216, none, some w351, none, none, none, none, none, none,
  none, none, none, some w2018
]
private def group48_pathWords54 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 581273530660, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 581592879685, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 0, 700386211990, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386211480, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755335217, 15727023137, 18646410017, 23211909921, 27238441761, 32369885745, 36329595681,
  40926265905, 45507564577, 0, 0, 15729124674, 18646410002, 23211909906, 27238441746, 0,
  36329595666, 0, 0, 0, 0, 0, 0, 0, 28327625235,
  32369885715, 36884005395, 40926265875, 45473939987, 0, 0, 0, 0, 23464653092,
  27793174820, 31517716772, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 0, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 43793086614, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138217, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1967274646, 2309170262, 0, 2735883638, 0,
  0, 0, 0, 0, 0, 0, 2309170263, 0, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2735883640
]⟩

private def group48_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910149431831, group48_pathWords54, 3, [5, 6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group48_pathWords54.checked 17910149431831 = true from checked_of_cells (cells := group48_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w11692, none, some w443, none, none, none,
  some w26, some w2, some w11637, none, some w624, none, some w527, some w50, none, none, none, none,
  some w11636, none, some w11691, none, none, some w56, none, none, none, none, some w27, none,
  some w1607, none, some w62, none, none, none, none, none, none, some w31, none, some w846,
  none, some w19949, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, none, none, some w12966,
  none, some w1204, none, none, none, some w51, some w15, some w1224, some w1846, none, some w124, some w88,
  none, none, none, some w14896, none, some w755, some w1817, some w12965, some w123, some w93, none, none,
  none, none, some w201, some w82, some w11367, some w1272, some w584, some w29877, none, none, none, none,
  none, some w239, some w1402, some w2978, some w15277, some w13237, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w15465,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w6056, none,
  none, some w25632, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w936
]
private def group48_pathWords55 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 515994379585, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 361107122050, 0, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 361088117155, 0, 515954272675,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  515953563220, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 581592883525, 0, 727586058565, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 0, 0, 34958042433,
  0, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27180378498, 32369885490,
  0, 40926265650, 45507564562, 0, 0, 0, 17490733475, 0, 27180304803,
  32369885475, 34917935523, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32249648724, 36349555220, 41392043604, 45474128660, 0, 0, 0, 0,
  0, 27793174853, 31837069637, 36349555013, 40391291205, 45474128197, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 45471765288,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023117843, 0, 0, 2842133011, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2736866663
]⟩

private def group48_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910153101839, group48_pathWords55, 3, [2, 6, 9]⟩
  ears := ⟨#[

]⟩
  edges := 20
  validPaths := (show group48_pathWords55.checked 17910153101839 = true from checked_of_cells (cells := group48_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3422, none, some w3306, none, none, some w11, none, none,
  none, some w2, some w3421, none, some w3305, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4850, some w68,
  some w196, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5230, some w6439, some w4987, some w14, some w245, some w1297, some w4157,
  some w79, some w41, none, none, some w17, some w4986, some w15, some w258, some w6917, some w4352, none, none,
  none, none, none, none, none, none, some w297, none, some w16, some w6184, none, none,
  none, none, some w73, some w22, none, some w503, none, none, none, none, none, none,
  none, some w87, some w532, some w1188, some w1484, some w734, none, none, none, none, none, none,
  some w96, some w23, some w882, none, none, none, none, none, none, none, none, some w115,
  some w35, some w7414, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w6509, none, none,
  none, none, none, none, none, none, none, none, none, some w2798, none, some w955,
  some w1702, none, none, none, none, none, none, none, none, some w2109, some w2065, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w2586
]
private def group48_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363049100065, 0, 516560626465, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 363049100050, 0, 516560626450, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 516504660325, 581592879685, 662249441125, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9805666865, 15727035425, 19451716385, 23211909921, 27188110113, 32369885745, 35524289313,
  40926265905, 45507564577, 0, 0, 15729124674, 19451716370, 23211909906, 27188110098, 32285039154,
  35524289298, 0, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45474136595, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36349554980, 0, 0, 0, 0, 0, 0,
  0, 27793175109, 31837065797, 36349555269, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390590070, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774151015, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774150505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 609655345, 0, 1164550945, 1418306337, 0, 0,
  0, 0, 0, 0, 0, 0, 1164550930, 1418306322, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1452945700
]⟩

private def group48_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17910165684759, group48_pathWords56, 3, [0, 1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 18
  validPaths := (show group48_pathWords56.checked 17910165684759 = true from checked_of_cells (cells := group48_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, none, some w50, none, none, none, some w476,
  none, none, none, none, none, some w56, none, none, none, none, some w27, some w109,
  none, none, none, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w369, some w14, some w26927, some w1572, some w27836,
  none, some w1037, none, none, some w1740, some w377, some w15, some w26924, some w1270, some w2501, some w124, some w88,
  none, none, none, some w26104, none, none, none, some w2758, some w123, some w176, none, none,
  none, none, some w1900, some w82, some w352, some w28017, some w1116, some w920, none, none, none, none,
  none, some w146, some w86, some w1978, none, none, none, none, none, none, none, none,
  some w159, some w3666, none, none, none, none, none, none, none, none, none, some w200,
  some w113, none, none, none, none, none, none, none, none, none, some w234, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, some w6838, none, none,
  none, none, none, some w2436, none, none, none, some w2063, none, none, none, none,
  none, some w17924, none, none, none, none, none, none, none, none, none, some w25659
]
private def group48_pathWords57 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630681377, 23211909921, 27810538817, 32373941569, 36400473409,
  0, 45507564081, 0, 0, 15728006162, 18630681362, 23211909906, 27810534482, 32373937234,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 17487526307, 0, 0,
  0, 36899733795, 40926265635, 45507564051, 0, 0, 0, 0, 23212995092,
  27793175060, 32373936724, 36899726100, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36400472389, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36400468566, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 1164417586, 0, 0,
  0, 0, 0, 2843104274, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 0, 2843103763, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2843103764
]⟩

private def group48_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738842255, group48_pathWords57, 3, [1, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group48_pathWords57.checked 17918738842255 = true from checked_of_cells (cells := group48_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, some w8049, none, none, none, none,
  some w26, some w2, some w698, none, some w793, some w9454, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w72, some w1510, none, none, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, some w15139, some w1067,
  none, none, none, none, some w1740, some w377, some w15, none, some w27464, some w2501, some w124, some w88,
  none, none, none, some w1173, some w12808, none, none, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, some w2675, some w266, none, some w1451, none, none, none, none,
  none, some w2019, some w86, some w1978, some w1288, some w1359, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w1685, some w6060, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230
]
private def group48_pathWords58 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 582407578945, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 582407505250,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 582407497300, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 32651765057, 36946732353,
  0, 0, 0, 0, 15728006162, 18630681362, 23211909906, 0, 32651691362,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22567877027, 0,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 32651683412, 36946650708, 0, 45507552020, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2023371284, 2275029524, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671
]⟩

private def group48_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738844175, group48_pathWords58, 3, [3, 6, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group48_pathWords58.checked 17918738844175 = true from checked_of_cells (cells := group48_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, none, none, none, none,
  some w26, some w2, none, some w636, none, some w549, none, some w50, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w1291, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, none, none,
  some w1299, none, none, none, some w1740, some w377, some w15, some w26681, none, some w2501, some w124, some w88,
  none, none, none, none, some w767, some w26667, none, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w929, none, none, none, none, none, none,
  some w2121, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w24422, none, some w25639, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group48_pathWords59 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 700637865880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 0,
  41391973697, 0, 0, 0, 15728006162, 18630681362, 23211909906, 27180378482, 0,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 0, 22567946659, 27180300707,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 45507293509, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2305954902, 0, 2842825814, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group48_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918738907663, group48_pathWords59, 3, [1, 5, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group48_pathWords59.checked 17918738907663 = true from checked_of_cells (cells := group48_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w31239, some w443, some w32548, none, none,
  some w26, some w2, none, some w30542, some w624, none, some w527, some w50, none, none, none, none,
  none, some w30539, some w417, some w31233, none, some w56, none, none, none, none, some w27, none,
  none, some w11703, some w62, some w11759, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, some w32883,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, some w32877, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w130, some w369, some w14, none, none, none,
  none, some w1204, none, none, some w1740, some w377, some w15, some w1224, none, some w2501, some w124, some w88,
  none, none, none, some w11269, some w26359, some w755, none, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, some w12967, some w584, some w326, none, none, none, none,
  none, some w2019, some w86, some w1978, some w282, some w29901, none, none, none, none, none, none,
  some w2121, some w90, some w28435, some w29900, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w28430, some w29895,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w10062
]
private def group48_pathWords60 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 559328748865, 662272697665,
  700760679745, 0, 0, 251665994770, 298089816850, 0, 434886055810, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 434884868515, 508216641955,
  558686960035, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 558675621460, 662249698900, 700390667860, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 727865037910, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 727834694440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 15729124673, 18630681377, 23211909921, 0, 0, 0,
  0, 43797407041, 0, 0, 15728006162, 18630681362, 23211909906, 27180378498, 0,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630672915, 22568008099, 27180304803,
  0, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 34958046804, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 41390606181, 45491564869, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 40670270550, 45491557462, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 40639927080, 45489668392,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736019065
]⟩

private def group48_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918743036431, group48_pathWords60, 3, [8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group48_pathWords60.checked 17918743036431 = true from checked_of_cells (cells := group48_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w15549, some w143, some w15614, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, some w11703, some w62, some w11759, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w483, none, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w15, none, none, none, none, none,
  none, none, none, some w11269, none, some w15001, some w248, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, some w12967, some w584, some w326, none, none, none, none,
  none, some w638, some w21, some w649, some w282, some w19070, none, none, none, none, none, none,
  some w693, some w23, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w23531,
  none, none, none, some w1089, none, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w2162, none, some w2802,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w17925
]
private def group48_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 434907879985, 508218087985, 559510166065, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 558675621460, 662249698900, 700390667860, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27181750833, 0, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 0, 0,
  0, 0, 0, 0, 0, 0, 18630672915, 0, 27181742499,
  31763630499, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 34958046804, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41390606181, 43774416741, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164417057, 0, 0, 0,
  2306233377, 0, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2275029284, 0, 2737337940, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843104296
]⟩

private def group48_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918743036439, group48_pathWords61, 3, [0, 3, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group48_pathWords61.checked 17918743036439 = true from checked_of_cells (cells := group48_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w5896, some w38, some w6225, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, none, some w5633,
  none, none, none, none, none, none, none, some w6, none, some w53, none, none,
  none, none, none, none, none, none, some w8, some w5379, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w6435, some w6438, some w5237, some w14, none, none, some w1366,
  some w79, some w283, none, none, some w17, some w5798, some w15, none, none, some w8528, some w267, some w9389,
  none, none, none, none, none, none, none, some w362, some w16, some w381, none, none,
  none, none, some w6899, some w22, none, none, none, none, none, none, none, none,
  none, some w6910, some w21, some w649, none, some w6530, none, none, none, none, none, none,
  some w6925, some w23, some w6489, some w192, none, none, none, none, none, none, none, some w115,
  some w170, some w619, none, none, none, none, none, none, none, none, some w5563, some w6966,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1089, some w193, some w1181, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w7273, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group48_pathWords62 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 565483820065, 662372242465,
  702385902625, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 727865959510, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 728048485735, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754351665, 15191135265, 18630673185, 23211909921, 0, 0, 36899734065,
  40926265905, 43896951841, 0, 0, 15729124674, 18630673170, 23211909906, 0, 0,
  35342738754, 41398265154, 43899118914, 0, 0, 0, 0, 0, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212863780,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27808436805, 32373936709, 36400468549, 0, 45491622469, 0, 0, 0,
  0, 0, 0, 32618128470, 36946650198, 40671192150, 45503030358, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 40853718375, 45503104359, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668664,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2306233377, 2557891617, 2843104289, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995704,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group48_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918747230743, group48_pathWords62, 3, [0, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group48_pathWords62.checked 17918747230743 = true from checked_of_cells (cells := group48_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group48_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w4191, some w132, some w4408, none, some w11, none, none,
  none, some w2, none, some w4190, some w131, some w4407, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, some w5615,
  some w196, some w6221, none, none, none, none, none, none, some w5, some w173, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w8477, some w245, some w1344, some w1366,
  some w79, some w41, none, none, some w17, some w377, some w12813, some w258, some w708, some w12972, none, none,
  none, none, none, none, some w12830, none, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w22, none, none, none, none, none, none, none, none,
  none, some w638, some w21, some w649, some w1484, some w734, none, none, none, none, none, none,
  some w693, some w23, some w882, some w19063, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w149, none, some w1089, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140
]
private def group48_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 435007628065, 508224447265, 568386495265, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 435007628050, 508224447250, 568386495250,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 567493171045, 662249441125, 700386416485, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 22690767649, 27188110113, 31764027953, 36899734065,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 22690767634, 27188110098, 31764027954,
  35524155954, 0, 0, 0, 0, 0, 0, 23212868115, 0,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 41391785829, 43774150501, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41390590070, 43774151030, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1737073441, 0,
  2306233377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262
]⟩

private def group48_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918755619351, group48_pathWords63, 3, [0, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group48_pathWords63.checked 17918755619351 = true from checked_of_cells (cells := group48_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch0 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group48_seed0, group48_seed1, group48_seed2, group48_seed3, group48_seed4, group48_seed5, group48_seed6, group48_seed7, group48_seed8, group48_seed9, group48_seed10, group48_seed11, group48_seed12, group48_seed13, group48_seed14, group48_seed15, group48_seed16, group48_seed17, group48_seed18, group48_seed19, group48_seed20, group48_seed21, group48_seed22, group48_seed23, group48_seed24, group48_seed25, group48_seed26, group48_seed27, group48_seed28, group48_seed29, group48_seed30, group48_seed31, group48_seed32, group48_seed33, group48_seed34, group48_seed35, group48_seed36, group48_seed37, group48_seed38, group48_seed39, group48_seed40, group48_seed41, group48_seed42, group48_seed43, group48_seed44, group48_seed45, group48_seed46, group48_seed47, group48_seed48, group48_seed49, group48_seed50, group48_seed51, group48_seed52, group48_seed53, group48_seed54, group48_seed55, group48_seed56, group48_seed57, group48_seed58, group48_seed59, group48_seed60, group48_seed61, group48_seed62, group48_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end

section
namespace RamseyC11.CliqueProfiles.Ear3Length8

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open ExactPathReplay TrianglePathBank

private def group49_pathCells0 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, none, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w30616,
  some w112, some w31285, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w173, some w129, some w32424,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w269, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w535, some w488, some w369, some w14, some w18295, some w275, some w18563,
  some w79, some w41, none, none, some w17, some w377, some w15, some w18294, some w289, some w18562, none, none,
  none, none, none, none, none, some w26916, none, some w362, some w16, some w381, none, none,
  none, none, some w553, some w406, some w956, some w27601, none, none, none, none, none, none,
  none, some w638, some w21, some w649, none, none, none, none, none, none, none, none,
  some w693, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, some w29106, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w413, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, some w612, some w11188, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3811, some w427, none, none, none, none, none, none, none, none,
  none, some w2382
]
private def group49_pathWords0 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436066726180,
  508292641060, 572968808740, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582407496790, 662249429110, 700386216310, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 700386207640, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754352177, 15728006177, 18630681377, 23211909921, 27254170401, 31768290081, 35810550561,
  40926265905, 45507564577, 0, 0, 15729124674, 18630681362, 23211909906, 27254170386, 31768290066,
  35810550546, 0, 0, 0, 0, 0, 0, 0, 27808580115,
  0, 36899734035, 40926265875, 45489668627, 0, 0, 0, 0, 23212994852,
  27256303908, 31768290084, 35810550564, 0, 0, 0, 0, 0, 0,
  0, 27810533957, 32373936709, 36400468549, 0, 0, 0, 0, 0,
  0, 0, 0, 32651682902, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 43774138519, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774137977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 2737068150, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586911832,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737067641
]⟩

private def group49_seed0 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17918772396567, group49_pathWords0, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group49_pathWords0.checked 17918772396567 = true from checked_of_cells (cells := group49_pathCells0) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells1 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, none, some w464, none, none,
  some w26, some w2, none, none, none, some w453, none, some w50, none, none, none, none,
  none, none, none, some w279, none, some w56, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w1058, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3384, some w691, some w369, some w14, none, none, none,
  none, some w8608, none, none, some w1740, some w377, some w15, none, some w1312, some w2501, some w124, some w88,
  none, none, none, some w134, none, none, some w1166, some w2758, some w123, some w93, none, none,
  none, none, some w1900, some w82, none, none, none, some w474, none, none, none, none,
  none, some w2019, some w86, some w1978, none, some w588, none, none, none, none, none, none,
  some w2121, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w1647, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w12449, none, none, none,
  none, some w2587, none, some w2436, none, none, none, none, none, none, none, some w4316,
  none, some w4323, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group49_pathWords1 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 0, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 0, 0, 0,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582407558230, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9572934977, 13581641025, 18630681377, 23211909921, 0, 0, 0,
  0, 43798455617, 0, 0, 15728006162, 18630681362, 23211909906, 0, 31763544722,
  36899733810, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 0,
  31763540387, 36899733795, 40926265635, 45507564563, 0, 0, 0, 0, 23212995092,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27810537797, 32373940549, 36400472389, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32651744342, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789866617, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 826632082, 0, 0, 0,
  0, 2306233362, 0, 2843104274, 0, 0, 0, 0, 0,
  0, 0, 2306233363, 0, 2843104275, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group49_seed1 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17919275713039, group49_pathWords1, 3, [1, 2, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group49_pathWords1.checked 17919275713039 = true from checked_of_cells (cells := group49_pathCells1) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells2 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, some w4636, none, none, none, none, none, none,
  some w26, some w2, none, some w477, none, none, some w228, some w50, none, none, none, some w25,
  none, some w4635, none, none, some w227, some w56, none, none, none, none, some w27, some w490,
  none, none, some w4424, some w397, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w942, some w1090, some w209, some w14, some w2252, some w5549, none,
  some w2504, some w141, none, none, none, some w51, some w15, none, some w851, some w913, some w124, some w142,
  none, none, none, some w158, some w111, none, some w5260, some w881, some w123, some w93, none, none,
  none, none, some w563, some w82, some w1322, some w5265, some w684, some w1276, none, none, none, none,
  none, some w752, some w86, none, none, none, none, none, none, none, none, none,
  some w862, some w90, none, none, none, none, none, none, none, none, none, some w1053,
  some w113, none, none, none, none, none, none, none, none, none, some w1129, some w114,
  none, none, none, none, none, none, none, none, none, some w1202, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w6068
]
private def group49_pathWords2 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 444690740545, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690813970, 0, 0,
  654820250530, 728121033010, 0, 0, 0, 298089816595, 0, 444690732115, 0,
  0, 654820250275, 728121032995, 0, 0, 0, 0, 371390558740, 444690731860,
  0, 0, 654820221460, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11434157361, 14335646241, 18630613537, 23211909921, 27793175873, 32373880129, 0,
  40926263841, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36344959906, 40926265650, 45507564306, 0, 0, 0, 18630613539, 23211909651, 0,
  32373871699, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211909652,
  27793175060, 32373871444, 36344930836, 40926261780, 45507564308, 0, 0, 0, 0,
  0, 27793170741, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373871446, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945605991, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41373881976, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43506821001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891348
]⟩

private def group49_seed2 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997926671, group49_pathWords2, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group49_pathWords2.checked 18038997926671 = true from checked_of_cells (cells := group49_pathCells2) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells3 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, some w4394, none, some w4199, none, some w110, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, some w25,
  none, none, some w3872, none, none, none, none, none, none, none, some w77, none,
  some w401, none, none, none, none, none, none, none, none, some w66, none, none,
  some w4652, some w3332, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, none, none, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w209, some w14, none, some w8523, some w526,
  some w80, some w449, none, none, some w183, some w6889, some w15, none, none, some w6484, some w85, some w204,
  none, none, none, some w158, some w111, none, none, some w7374, none, none, none, none,
  none, none, some w264, some w168, some w2890, some w1109, some w7942, some w5599, none, none, none, none,
  none, some w308, some w169, some w10208, some w4806, some w5052, none, none, none, none, none, none,
  some w336, some w174, none, none, none, none, none, none, none, none, none, some w385,
  some w167, none, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w5205, some w829, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724
]
private def group49_pathWords3 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 361627223905, 0, 517982078305, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 298089816595, 0, 0, 517981955395,
  0, 0, 0, 0, 0, 0, 0, 371390554420, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 654815961925, 728120763205, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18630613537, 23211909921, 0, 32373949793, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18162939410, 23211909906, 0, 0,
  36946859538, 40926266130, 45507564594, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 36945618243, 0, 0, 0, 0, 0, 0, 23211909684,
  27793170740, 32373872212, 36946712148, 40925997620, 45507547700, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 36340671301, 40925995845, 45507547973, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1164413346, 1450744370, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372
]⟩

private def group49_seed3 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18038997927463, group49_pathWords3, 3, [1, 3, 4]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group49_pathWords3.checked 18038997927463 = true from checked_of_cells (cells := group49_pathCells3) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells4 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w2555, none, some w614, some w11, none, none,
  none, some w2, none, none, none, none, some w1396, none, none, none, none, some w25,
  none, none, some w15579, none, some w15683, some w0, none, none, none, none, some w7, none,
  none, none, some w598, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w15662, some w1610, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26041, some w209, some w14, some w4570, some w18433, some w1375,
  some w79, some w41, none, none, some w17, some w51, some w15, none, none, none, none, some w2026,
  none, none, none, some w158, some w111, some w26707, none, none, some w16, some w29092, none, none,
  none, none, some w73, some w22, none, none, some w2449, some w1009, none, none, none, none,
  none, some w87, some w21, none, some w1057, none, none, none, none, none, none, none,
  some w96, some w23, some w28449, some w2219, none, none, none, none, none, none, none, some w115,
  some w35, some w2398, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w6395, none, some w193, some w17752, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w5217, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w4757
]
private def group49_pathWords4 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 508217764225, 0, 654820256305,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  662255920450, 0, 0, 0, 0, 298089816595, 0, 0, 508218218515,
  0, 662034610195, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653164430695, 728017028455, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15607359361, 18630613537, 23211909921, 27181427073, 31763638657, 36344965681,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  0, 0, 43780629826, 0, 0, 0, 18630613539, 23211909651, 27181881363,
  0, 0, 40926265875, 43559319571, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40822776918, 45501064278, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 45501007207, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985227313,
  0, 2557891617, 2722457473, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551334247, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2722457481
]⟩

private def group49_seed4 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000023575, group49_pathWords4, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group49_pathWords4.checked 18039000023575 = true from checked_of_cells (cells := group49_pathCells4) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells5 : List (Option (WordWitness 10)) := [
  none, some w24, some w104, some w3, none, none, some w19542, none, some w110, some w13, none, none,
  none, some w2, none, none, some w7454, none, some w8074, some w12, none, none, none, some w25,
  none, none, none, none, some w19782, none, none, none, none, none, some w77, none,
  none, none, some w598, none, none, none, none, none, none, some w66, none, none,
  none, none, none, none, none, none, none, none, some w74, none, none, none,
  none, none, none, none, none, none, none, some w81, some w19744, some w15762, none, none,
  none, none, none, none, none, none, some w94, none, none, none, none, none,
  none, none, none, none, none, some w103, none, none, none, none, none, none,
  none, none, none, none, none, some w18013, none, some w209, some w14, some w18273, some w18434, some w526,
  some w80, some w449, none, none, some w183, some w51, some w15, some w15005, none, none, some w85, some w13187,
  none, none, none, some w158, some w111, none, none, none, none, some w19048, none, none,
  none, none, some w264, some w168, none, none, some w2449, some w1009, none, none, none, none,
  none, some w308, some w169, none, some w1057, none, none, none, none, none, none, none,
  some w336, some w174, some w18845, some w15475, none, none, none, none, none, none, none, some w385,
  some w167, some w19274, none, none, none, none, none, none, none, none, some w455, some w161,
  none, none, none, none, none, none, none, none, none, some w540, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w3130, none, some w2163, some w12667, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w17640, some w2588, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w1549
]
private def group49_pathWords5 : PathTable 10 := ⟨#[
  0, 182946518065, 224789043745, 298089816865, 0, 0, 508218747265, 0, 654820260385,
  728121033505, 0, 0, 0, 298089816850, 0, 0, 508219267090, 0,
  662303045650, 728121033490, 0, 0, 0, 298089816595, 0, 0, 0,
  0, 661987484995, 0, 0, 0, 0, 0, 371390554420, 0,
  0, 0, 662265427540, 0, 0, 0, 0, 0, 0,
  444690731845, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517981942870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591129691495, 653147719015, 728016045415, 0, 0,
  0, 0, 0, 0, 0, 0, 661982041720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 696108017545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11329169281, 0, 18630613537, 23211909921, 27182410113, 31763704193, 36344969761,
  40926266145, 45507564593, 0, 0, 14049315234, 18630613554, 23211909906, 27182929938, 0,
  0, 40926266130, 43827755026, 0, 0, 0, 18630613539, 23211909651, 0,
  0, 0, 0, 43512194371, 0, 0, 0, 0, 23211909684,
  27793170740, 0, 0, 41374217812, 43790136916, 0, 0, 0, 0,
  0, 27793171269, 32373871429, 0, 41391589221, 0, 0, 0, 0,
  0, 0, 0, 32373879894, 36945605718, 40821732438, 45501002838, 0, 0,
  0, 0, 0, 0, 0, 36945741159, 41373877607, 45501072743, 0,
  0, 0, 0, 0, 0, 0, 0, 41376044664, 43506751096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43541424009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985231393,
  0, 2557891633, 2739234689, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2551399783, 2719171943,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2739234697
]⟩

private def group49_seed5 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039000023591, group49_pathWords5, 3, [0, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group49_pathWords5.checked 18039000023591 = true from checked_of_cells (cells := group49_pathCells5) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells6 : List (Option (WordWitness 10)) := [
  none, some w65, some w166, some w3, none, none, none, none, some w3722, none, none, none,
  some w26, some w2, none, none, some w5068, none, some w354, some w50, none, none, none, some w25,
  none, none, some w4197, none, some w3319, some w56, none, none, none, none, some w27, none,
  none, none, some w215, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3437, some w408, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w4982, some w130, some w1318, some w14, none, none, none,
  some w2344, some w5575, none, none, none, some w51, some w15, some w6901, none, some w913, some w124, some w771,
  none, none, none, some w158, some w111, some w4773, none, some w881, some w123, some w93, none, none,
  none, none, some w4140, some w82, none, none, some w1587, some w1130, none, none, none, none,
  none, some w4775, some w86, none, some w1160, none, none, none, none, none, none, none,
  some w4582, some w90, some w4365, some w679, none, none, none, none, none, none, none, some w4790,
  some w657, some w1357, none, none, none, none, none, none, none, none, some w768, some w114,
  none, none, none, none, none, none, none, none, none, some w743, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w3133
]
private def group49_pathWords6 : PathTable 10 := ⟨#[
  0, 153168078145, 217592587585, 298089816865, 0, 0, 0, 0, 662021039425,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216707490, 0,
  662372242450, 728121033010, 0, 0, 0, 298089816595, 0, 0, 508216650115,
  0, 661983160195, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 661982312020, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653810287975, 728049468775, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 11333494081, 15729124673, 18630588961, 23211909921, 0, 0, 0,
  41398265153, 43545748801, 0, 0, 0, 18630613554, 23211909906, 27180370338, 0,
  36344959906, 40926265650, 43896951826, 0, 0, 0, 18630613539, 23211909651, 27180312963,
  0, 36344959651, 40926265635, 45507564563, 0, 0, 0, 0, 23211516436,
  27793175060, 0, 0, 41376314964, 43507021396, 0, 0, 0, 0,
  0, 27786879301, 32373940549, 0, 41373894501, 0, 0, 0, 0,
  0, 0, 0, 32273208406, 36946711638, 40863142998, 45503091798, 0, 0,
  0, 0, 0, 0, 0, 35334997351, 40854701415, 45503038823, 0,
  0, 0, 0, 0, 0, 0, 0, 41373947512, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43507869577, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2587391572
]⟩

private def group49_seed6 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18039006315023, group49_pathWords6, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 26
  validPaths := (show group49_pathWords6.checked 18039006315023 = true from checked_of_cells (cells := group49_pathCells6) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells7 : List (Option (WordWitness 10)) := [
  none, some w65, some w30120, some w3, none, some w4842, none, none, some w152, none, none, none,
  some w26, some w2, some w769, some w600, none, none, some w151, some w50, none, none, none, some w3301,
  some w1010, some w3560, none, none, some w31948, some w56, none, none, none, none, some w27, some w109,
  none, none, some w3881, some w580, none, none, none, none, none, some w30741, none, none,
  none, none, none, none, none, none, none, none, some w31149, none, none, none,
  none, none, none, none, none, none, none, some w31690, none, none, none, none,
  none, none, none, none, none, none, some w32201, none, none, none, none, none,
  none, none, none, none, none, some w32636, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w5239, some w14, some w6115, some w15124, some w290,
  some w2985, some w1037, none, none, none, some w51, some w15, some w2076, some w1270, some w292, some w124, some w88,
  none, none, none, some w5240, some w1598, some w2288, some w5821, some w27767, some w123, some w176, none, none,
  none, none, some w201, some w82, some w352, some w7908, some w1116, some w920, none, none, none, none,
  none, some w146, some w27400, none, none, none, none, none, none, none, none, none,
  some w159, some w28135, none, none, none, none, none, none, none, none, none, some w200,
  some w28824, none, none, none, none, none, none, none, none, none, some w234, some w29409,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w6410, none, none, none, none, none, none, none, none, none, some w3132
]
private def group49_pathWords7 : PathTable 10 := ⟨#[
  0, 153168078145, 216199109185, 298089816865, 0, 444690879025, 0, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 444690797650, 0, 0,
  654820287250, 728121033010, 0, 0, 0, 320385470995, 371390562595, 444690878995, 0,
  0, 654820119715, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 0, 654820119460, 728121025300, 0, 0, 0, 0, 0,
  444690862885, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517984039510, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591163237735, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662518781560, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 704695854985,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 20024091937, 23211909921, 27793179937, 32374018609, 36344996641,
  40926267953, 45507564081, 0, 0, 0, 18630613554, 23211909906, 27793178930, 32373937234,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 20024091939, 23211910163, 27793178915,
  32374018579, 36344829091, 40926265635, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36344828836, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32374002469, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936726, 36947702358, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41407423847, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 44043490936,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557891091, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092
]⟩

private def group49_seed7 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314786959, group49_pathWords7, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords7.checked 18451314786959 = true from checked_of_cells (cells := group49_pathCells7) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells8 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, some w13294, none, some w4027, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w793, none, some w151, some w50, none, none, none, none,
  some w11645, none, some w3082, none, none, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w31150, none,
  some w3089, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w6445, some w14, none, some w5262, some w290,
  some w2985, none, none, none, some w25913, some w51, some w15, some w2076, none, some w292, some w124, some w88,
  none, none, none, some w4139, some w1598, some w2288, some w6473, some w4797, some w123, some w93, none, none,
  none, none, some w201, some w82, some w582, some w266, some w6940, some w1451, none, none, none, none,
  none, some w239, some w86, some w5552, some w1288, some w1359, none, none, none, none, none, none,
  some w27401, some w90, none, none, none, none, none, none, none, none, none, some w28136,
  some w113, none, none, none, none, none, none, none, none, none, some w28825, some w114,
  none, none, none, none, none, none, none, none, none, some w29410, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4545
]
private def group49_pathWords8 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 363621474865, 0, 517984313905, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 517982995810, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 363621474835, 0, 517984313875,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517984039525, 0, 654816918085, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 20024091185, 23211909921, 0, 32374019617, 36344996641,
  40926267953, 0, 0, 0, 13231556450, 18630613554, 23211909906, 27793178930, 0,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 20024091155, 23211910163, 27793178915,
  32374019619, 36947976723, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941844, 36946650708, 40926057380, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36341627461, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32374002470, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947702375, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41407424120, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44043495305, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2557878597
]⟩

private def group49_seed8 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314788879, group49_pathWords8, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group49_pathWords8.checked 18451314788879 = true from checked_of_cells (cells := group49_pathCells8) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells9 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w3555, none, some w2361, none, some w152, some w11, none, none,
  none, some w2, some w3554, none, some w2360, none, some w151, none, none, none, none, none,
  some w195, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w4643, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w4560, some w6089, some w2881, some w14, some w1764, some w6923, some w2983,
  some w7397, some w41, none, none, some w17, some w2880, some w15, none, some w4585, some w2982, some w1201, none,
  none, none, none, none, some w1024, some w554, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w6140, some w160, some w475, none, none, none, none, none, none,
  some w5007, some w23, none, none, none, none, none, none, none, none, none, some w5021,
  some w35, none, none, none, none, none, none, none, none, none, some w6504, some w37,
  none, none, none, none, none, none, none, none, none, some w6524, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, some w1814, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group49_pathWords9 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 363621475105, 0, 517984314145, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 363621475090, 0, 517984314130, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517984097125, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9841440305, 14621975585, 20024091425, 23211909921, 27793179185, 32374019633, 36947976993,
  40926159905, 45507564577, 0, 0, 15729124674, 20024091410, 23211909906, 0, 32374019634,
  36947976978, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36947759973, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32374006070, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36947759975, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41408345720, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44058240905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 1985258273,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group49_seed9 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314790935, group49_pathWords9, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group49_pathWords9.checked 18451314790935 = true from checked_of_cells (cells := group49_pathCells9) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells10 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w2689, none, some w2561, some w152, none, none, none,
  some w26, some w2, some w769, some w636, none, some w549, some w151, some w50, none, none, none, none,
  some w1010, some w2034, none, some w2045, none, some w56, none, none, none, none, some w27, none,
  none, some w97, none, none, none, none, none, none, none, some w31, none, some w6566,
  none, none, none, none, none, none, none, none, some w34, none, some w2266, some w506,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w3974, none, some w290,
  some w9362, none, none, none, none, some w51, some w15, some w2076, none, some w292, some w124, some w88,
  none, none, none, none, some w3145, some w2288, none, some w4360, some w6159, some w93, none, none,
  none, none, some w201, some w82, none, some w407, some w343, none, none, none, none, none,
  none, some w239, some w86, some w284, some w4366, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w268,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11169
]
private def group49_pathWords10 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 435043201585, 0, 591167648305, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 434886056050, 0, 591146538610,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 435043201555, 0,
  591167648275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591163238245, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654748918870, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27190200097, 0, 36344996641,
  41411834417, 0, 0, 0, 0, 18630613554, 23211909906, 27793178930, 0,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 22726341139, 27793178915,
  0, 36947978019, 41411834387, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 36946736724, 41390601812, 0, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946650981, 40921807429, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2587964024
]⟩

private def group49_seed10 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451314852367, group49_pathWords10, 3, [1, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group49_pathWords10.checked 18451314852367 = true from checked_of_cells (cells := group49_pathCells10) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells11 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w5612, none, some w152, none, none, none,
  some w26, some w2, some w769, none, some w624, none, some w151, some w50, none, none, none, none,
  some w1010, none, some w4024, none, some w3725, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  some w32203, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w3879, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w139, some w14, some w18286, some w5541, some w290,
  some w5036, some w15412, none, none, none, some w51, some w15, some w2076, none, some w292, some w124, some w88,
  none, none, none, none, some w1598, some w15014, some w6120, none, some w123, some w5044, none, none,
  none, none, some w201, some w82, none, none, some w584, some w326, none, none, none, none,
  none, some w239, some w86, none, some w282, some w29411, none, none, none, none, none, none,
  some w232, some w90, some w5564, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w14684
]
private def group49_pathWords11 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 508226535985, 0, 654820287265,
  0, 0, 0, 251665994770, 298089816850, 371390562610, 0, 508216715650, 0,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 508226535955,
  0, 662589374995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 662518794085, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 653392495975, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630613553, 23211909921, 27190198833, 31764158497, 36344996641,
  41411835937, 44114084401, 0, 0, 0, 18630613554, 23211909906, 27793178930, 0,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 0, 23211910163, 27190198803,
  31764158499, 0, 40926265635, 44114084371, 0, 0, 0, 0, 23211909908,
  27793175060, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 44043503461, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40837030998, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2552314437
]⟩

private def group49_seed11 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451318981135, group49_pathWords11, 3, [1, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group49_pathWords11.checked 18451318981135 = true from checked_of_cells (cells := group49_pathCells11) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells12 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w415, none, some w5612, none, some w152, some w11, none, none,
  none, some w2, none, none, none, none, some w151, none, none, none, none, none,
  some w195, none, some w4024, none, some w3725, some w0, none, none, none, none, some w7, none,
  none, none, some w62, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w3879, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w5516, some w4766, some w139, some w14, some w1764, some w5541, some w290,
  some w5036, some w41, none, none, some w17, some w51, some w15, none, none, some w292, some w1201, none,
  none, none, none, none, some w1024, some w554, some w6120, none, some w16, some w5044, none, none,
  none, none, some w73, some w22, none, none, some w584, some w326, none, none, none, none,
  none, some w87, some w21, none, some w282, none, none, none, none, none, none, none,
  some w96, some w23, some w5564, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1814, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307
]
private def group49_pathWords12 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390562865, 0, 508226535985, 0, 654820287265,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  654820287250, 0, 0, 0, 0, 0, 371390562835, 0, 508226535955,
  0, 662589374995, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 653392495975, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10861496881, 15642032161, 18630613553, 23211909921, 27793179185, 31764158497, 36344996641,
  41411835937, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 0,
  36344996626, 40926267954, 0, 0, 0, 0, 0, 23211910179, 27793179155,
  31764158499, 0, 40926265875, 44114084371, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40837030998, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1985258273,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831
]⟩

private def group49_seed12 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451318981143, group49_pathWords12, 3, [0, 6, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group49_pathWords12.checked 18451318981143 = true from checked_of_cells (cells := group49_pathCells12) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells13 : List (Option (WordWitness 10)) := [
  none, some w1774, some w5312, some w3, some w30426, none, none, some w2559, some w152, some w5094, none, none,
  some w26, some w2, some w769, none, none, some w453, some w151, some w50, none, none, none, none,
  some w1010, none, none, some w1956, none, some w5093, none, none, none, none, some w27, none,
  none, none, none, some w135, none, none, none, none, none, some w31, none, none,
  none, some w32640, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, some w26880, some w6464, some w290,
  some w2985, some w7980, none, none, some w950, some w51, some w15, some w2076, some w1312, some w292, some w124, some w88,
  none, none, none, some w134, some w1598, some w2288, some w2808, some w4791, some w123, some w93, none, none,
  none, none, some w787, some w82, none, none, none, some w474, none, none, none, none,
  none, some w992, some w86, none, none, some w588, none, none, none, none, none, none,
  some w1022, some w90, none, some w29412, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w894, none, some w25263, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group49_pathWords13 : PathTable 10 := ⟨#[
  0, 178365221425, 250272516385, 298089816865, 371390036545, 0, 0, 581519970865, 654820287265,
  705825378865, 0, 0, 251665994770, 298089816850, 371390562610, 0, 0, 581519358610,
  654820287250, 728121033010, 0, 0, 0, 0, 371390562595, 0, 0,
  581519970835, 0, 705825378835, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 704696125285, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 27792652865, 31764156977, 36344996641,
  40926267953, 44114086177, 0, 0, 13226113170, 18630613554, 23211909906, 27793178930, 31763544722,
  36344996626, 40926265650, 45507564562, 0, 0, 0, 18630611475, 23211910163, 27793178915,
  31764156947, 36344998179, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 0, 0, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 0, 0, 43774478181, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 44043507830, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2271559986, 0, 2757130386, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group49_seed13 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨18451851657743, group49_pathWords13, 3, [1, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords13.checked 18451851657743 = true from checked_of_cells (cells := group49_pathCells13) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells14 : List (Option (WordWitness 10)) := [
  none, some w65, some w30121, some w3, none, none, some w634, none, some w31933, none, none, none,
  some w26, some w2, some w698, some w788, some w793, none, none, some w50, none, none, none, some w310,
  some w609, some w731, none, none, some w31932, some w56, none, none, none, none, some w27, none,
  some w31168, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w31161, none, none, none,
  none, none, none, none, none, none, none, some w31706, none, none, none, none,
  none, none, none, none, none, none, some w32233, none, none, none, none, none,
  none, none, none, none, none, some w32673, none, none, none, none, none, none,
  none, none, none, none, none, some w25835, some w130, some w3822, some w14, none, some w27419, some w1067,
  some w353, none, none, none, none, some w51, some w15, some w1343, some w1920, some w1273, some w363, some w88,
  none, none, none, some w4564, some w2667, some w1354, some w12950, some w27728, some w123, some w93, none, none,
  none, none, some w26600, some w82, some w27418, some w997, some w3286, some w1451, none, none, none, none,
  none, some w239, some w86, none, some w1288, some w1359, none, none, none, none, none, none,
  some w27411, some w28157, none, none, none, none, none, none, none, none, none, some w28156,
  some w28861, none, none, none, none, none, none, none, none, none, some w28860, some w29489,
  none, none, none, none, none, none, none, none, none, some w29487, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w2063, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w24897
]
private def group49_pathWords14 : PathTable 10 := ⟨#[
  0, 153168078145, 216485438785, 298089816865, 0, 0, 517983069505, 0, 654817076545,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 444690940210, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 299196965395, 361086028195, 444690940195, 0,
  0, 654816920995, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517985411860, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517985276710, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591183032935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662835504760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 709763426185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008577, 15729124673, 18699810337, 23211909921, 0, 32374088241, 36946732353,
  40926290721, 0, 0, 0, 0, 18630613554, 23211909906, 27793183762, 32374079794,
  36946658658, 40926290706, 45507564562, 0, 0, 0, 18699810339, 24319058451, 27793183763,
  32374088211, 36341630371, 40926265635, 45507564563, 0, 0, 0, 0, 24319058452,
  27793175060, 32374088212, 36345360916, 40926290708, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 40926064965, 45507551557, 0, 0, 0,
  0, 0, 0, 32374079782, 36948939558, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36948939367, 41427219047, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427215992, 44360214136,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44360165257, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2589336340
]⟩

private def group49_seed14 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070602767, group49_pathWords14, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group49_pathWords14.checked 19001070602767 = true from checked_of_cells (cells := group49_pathCells14) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells15 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w231, some w9443, none, some w4423, some w11, none, none,
  none, some w2, some w136, none, none, none, some w4422, none, none, none, none, none,
  some w5605, some w63, some w5895, none, none, some w0, none, none, none, none, some w7, none,
  none, none, some w122, none, none, none, none, none, none, some w4, some w211, none,
  some w5906, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w987, some w12951, some w7907,
  some w353, some w41, none, none, some w17, some w359, some w15, none, none, some w8532, some w363, none,
  none, none, none, none, some w10134, some w1321, some w424, some w9327, some w16, some w445, none, none,
  none, none, some w73, some w22, none, some w502, some w1325, none, none, none, none, none,
  none, some w87, some w21, some w871, some w11486, none, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w7279
]
private def group49_pathWords15 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690940465, 517985419825, 0, 654819304225,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  654819304210, 0, 0, 0, 0, 0, 389104943635, 444690940435, 517985419795,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 654819070885, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793183777, 32374088737, 36344013601,
  40926290721, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 0,
  36344013586, 40926290706, 0, 0, 0, 0, 0, 24319058979, 27793183779,
  32374080019, 36949082643, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 36345360676, 40926290724, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926192549, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2586911845
]⟩

private def group49_seed15 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070608919, group49_pathWords15, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group49_pathWords15.checked 19001070608919 = true from checked_of_cells (cells := group49_pathCells15) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells16 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w231, none, some w107, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w63, none, none, none, some w0, none, none, none, none, some w7, some w3184,
  none, some w3087, some w122, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w3314, none, some w91,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w3967, some w3820, some w2248, some w14, some w2388, some w1466, some w2446,
  some w353, some w41, none, none, some w17, some w2247, some w15, some w2495, none, some w2543, some w363, none,
  none, none, none, none, none, some w1321, some w424, none, some w16, some w92, none, none,
  none, none, some w3827, some w22, none, some w502, some w4006, none, none, none, none, none,
  none, some w87, some w21, none, none, some w189, none, none, none, none, none, none,
  some w96, some w23, some w181, some w523, none, none, none, none, none, none, none, some w3671,
  some w35, none, none, none, none, none, none, none, none, none, some w4005, some w37,
  none, none, none, none, none, none, none, none, none, some w4622, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9970,
  none, some w149, none, some w2659, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, some w3808, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1372
]
private def group49_pathWords16 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444690940465, 0, 591152960545, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444690940435, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 436635906340,
  0, 591185522980, 654820651300, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591183090550, 0, 728117617750, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9758672689, 14908281889, 18699809569, 23211909921, 27289744161, 32374080049, 36949095201,
  40926290721, 45507564577, 0, 0, 15729124674, 18699809554, 23211909906, 27289744146, 0,
  36949095186, 40926290706, 0, 0, 0, 0, 0, 0, 27793183779,
  32374080019, 0, 40926265875, 45507564579, 0, 0, 0, 0, 24319045924,
  27793174820, 0, 36345360676, 41429709092, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 0, 0, 45507351109, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 40922850390, 45507355734, 0, 0,
  0, 0, 0, 0, 0, 36948943159, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41427276664, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44361136009, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168738097, 0, 1737073441, 0,
  2271585057, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 2271585060, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268144726
]⟩

private def group49_seed16 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001070731799, group49_pathWords16, 3, [0, 3, 5, 7]⟩
  ears := ⟨#[

]⟩
  edges := 13
  validPaths := (show group49_pathWords16.checked 19001070731799 = true from checked_of_cells (cells := group49_pathCells16) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells17 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, some w788, some w624, none, some w527, some w50, none, none, none, none,
  none, some w731, some w417, none, none, some w56, none, none, none, none, some w27, none,
  some w7457, none, some w550, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w8732, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w139, some w14, some w12870, some w15080, none,
  some w353, some w1204, none, none, none, some w51, some w15, some w1343, some w1920, none, some w363, some w88,
  none, none, none, some w11259, none, some w1354, some w6916, none, some w7961, some w93, none, none,
  none, none, some w201, some w82, some w12915, some w997, some w11534, some w10338, none, none, none, none,
  none, some w239, some w86, none, some w282, none, none, none, none, none, none, none,
  some w232, some w90, some w13148, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w1281,
  none, none, none, none, some w17722, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17642
]
private def group49_pathWords17 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 444690940210, 508216715650, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 444690940195, 508216641955,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  508326060820, 0, 654820651540, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 662835505270, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18630613553, 23211909921, 27785405761, 31770378801, 0,
  40926290721, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27793183762, 32374079794,
  0, 40926290706, 45507564562, 0, 0, 0, 17490732451, 0, 27793183763,
  31770378771, 0, 41429729811, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 31770378772, 36345360916, 41429729812, 44400386836, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 0, 41390606181, 0, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 41427216502, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1164411441, 0, 0, 0,
  0, 2589358113, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2552314452
]⟩

private def group49_seed17 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨19001074795023, group49_pathWords17, 3, [0, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 16
  validPaths := (show group49_pathWords17.checked 19001074795023 = true from checked_of_cells (cells := group49_pathCells17) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells18 : List (Option (WordWitness 10)) := [
  none, some w65, some w30124, some w3, none, none, none, some w499, some w31900, none, none, none,
  some w26, some w2, none, some w636, some w977, some w549, none, some w50, none, none, none, some w2155,
  none, some w458, some w1038, none, some w31895, some w56, none, none, none, none, some w27, none,
  none, some w97, some w3438, none, none, none, none, none, none, some w31, none, some w31729,
  some w834, none, none, none, none, none, none, none, some w34, none, none, some w506,
  none, none, none, none, none, none, none, some w31722, none, none, none, none,
  none, none, none, none, none, none, some w32254, none, none, none, none, none,
  none, none, none, none, none, some w32698, none, none, none, none, none, none,
  none, none, none, none, none, some w25851, some w130, some w3968, some w14, none, none, some w27651,
  some w1299, none, none, none, none, some w51, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w6890, some w3653, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w26527, some w82, none, some w28189, some w1315, none, none, none, none, none,
  none, some w27027, some w86, some w1422, some w28903, some w929, none, none, none, none, none, none,
  some w232, some w90, some w774, some w943, none, none, none, none, none, none, none, some w28183,
  some w28890, none, none, none, none, none, none, none, none, none, some w28889, some w29540,
  none, none, none, none, none, none, none, none, none, some w29539, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w9962, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w24917
]
private def group49_pathWords18 : PathTable 10 := ⟨#[
  0, 153168078145, 216771749185, 298089816865, 0, 0, 0, 591147787585, 654751458625,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 517986402610, 591146538610,
  0, 728121033010, 0, 0, 0, 298141118995, 0, 434884807075, 517986402595,
  0, 654748964515, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 654748919380, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 591203021125, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591201047335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 663123735160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 714375112585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613318977, 15729124673, 18633819937, 23211909921, 0, 0, 36276168001,
  41391973697, 0, 0, 0, 0, 18630613554, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18633819939, 23263212051, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23263212052,
  27793175060, 0, 36950188820, 40926589460, 0, 0, 0, 0, 0,
  0, 28614009157, 32373940549, 36350140741, 41447207237, 45507293509, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 40921928790, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 36950065447, 41445233447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41445233272, 44648444536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648441737, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1093110179, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2590450452
]⟩

private def group49_seed18 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582294031, group49_pathWords18, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group49_pathWords18.checked 20100582294031 = true from checked_of_cells (cells := group49_pathCells18) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells19 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w8682, some w390, some w10438, none, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w8681, some w205, some w9467, none, some w0, none, none, none, none, some w7, some w155,
  none, none, some w9473, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, some w185, some w9472, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w482, some w414, some w274, some w14, some w302, some w749, some w11455,
  some w13106, some w41, none, none, some w17, some w273, some w15, some w303, none, none, some w13105, none,
  none, none, none, none, none, some w12893, some w1271, some w512, some w16, some w333, none, none,
  none, none, some w432, some w22, none, some w15168, some w639, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w1250, none, none, none, none, none, none, none, none, some w286,
  some w35, none, none, none, none, none, none, none, none, none, some w355, some w37,
  none, none, none, none, none, none, none, none, none, some w402, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1140, some w612, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w5499
]
private def group49_pathWords19 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 457824354865, 517986402865, 591203222065, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 457824354835, 517986402835,
  591203222035, 0, 728121033235, 0, 0, 0, 0, 371390558500, 435815067940,
  0, 0, 654804922660, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 591146403190, 654802293670, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9755466289, 15729120289, 18648507169, 23211909921, 27238441761, 32374150177, 36950201377,
  40925307681, 45507564577, 0, 0, 15729124674, 18648507154, 23211909906, 27238441746, 0,
  0, 40925307666, 0, 0, 0, 0, 0, 0, 28614022179,
  32374150179, 36950065683, 40926265875, 45507494419, 0, 0, 0, 0, 23498207524,
  27793174820, 0, 36329632036, 40926589220, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41390589302, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774138249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2309170262, 2586911830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985848
]⟩

private def group49_seed19 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100582752791, group49_pathWords19, 3, [5, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group49_pathWords19.checked 20100582752791 = true from checked_of_cells (cells := group49_pathCells19) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells20 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w977, none, some w527, some w50, none, none, none, none,
  none, none, some w1038, none, none, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, some w30994, none,
  some w834, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w32255, some w604, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w130, some w7849, some w14, none, some w27298, none,
  some w28464, some w1204, none, none, some w25906, some w51, some w15, some w1224, some w1445, some w2341, some w124, some w88,
  none, none, none, some w3144, some w26358, some w755, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w26521, some w82, some w27274, none, some w1315, some w326, none, none, none, none,
  none, some w27010, some w86, some w1422, some w28909, some w29561, none, none, none, none, none, none,
  some w232, some w90, none, some w1055, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w28891, some w114,
  none, none, none, none, none, none, none, none, none, some w29541, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w2112, some w936, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w25340
]
private def group49_pathWords20 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 517986402610, 0,
  662251595650, 728121033010, 0, 0, 0, 0, 0, 0, 517986402595,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 509650022725, 0, 654825431365, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 663123735175, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729124673, 18633818673, 23211909921, 0, 32249636161, 0,
  40839570753, 43797407041, 0, 0, 13226125698, 18630613554, 23211909906, 27180378498, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18633818643, 22568007331, 27180304803,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23263191828,
  27793175060, 31853126420, 0, 40926589460, 43774408276, 0, 0, 0, 0,
  0, 28613685573, 32373940549, 36350140741, 41447596357, 44686258501, 0, 0, 0,
  0, 0, 0, 32373937238, 36946711638, 0, 45502108758, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41445233448, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44648444553, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2552317287, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2790527625
]⟩

private def group49_seed20 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100586422799, group49_pathWords20, 3, [6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group49_pathWords20.checked 20100586422799 = true from checked_of_cells (cells := group49_pathCells20) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells21 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w390, none, some w13435, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w205, none, some w13434, some w0, none, none, none, none, some w7, none,
  some w112, none, none, none, none, none, none, none, none, some w4, none, none,
  some w263, none, none, none, none, none, none, none, some w5, none, some w129, none,
  none, none, none, none, none, none, none, some w6, some w13404, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w14862, some w14887, some w12795, some w14, some w15062, some w275, some w1523,
  some w15355, some w41, none, none, some w17, some w12794, some w15, none, some w289, none, none, none,
  none, none, none, none, none, some w15061, some w1271, some w512, some w16, some w15426, none, none,
  none, none, some w14986, some w406, some w15100, none, some w15289, none, none, none, none, none,
  none, some w87, some w21, some w618, some w1240, none, none, none, none, none, none, none,
  some w96, some w23, some w1710, some w1069, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4746, none,
  none, none, none, none, some w12609, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2872
]
private def group49_pathWords21 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 517986402865, 0, 663161750065,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 517986402835,
  0, 663161750035, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508292641060, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 654825427525, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 662249429110, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 654246492775, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9756437041, 15677805601, 18664039201, 23211909921, 28613886513, 31768290081, 36950065713,
  41447609377, 45507564577, 0, 0, 15729124674, 18664039186, 23211909906, 0, 31768290066,
  0, 0, 0, 0, 0, 0, 0, 0, 28613886483,
  32374150179, 36950065683, 40926265875, 44686459411, 0, 0, 0, 0, 23746720036,
  27256303908, 32303100196, 0, 40893034788, 0, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36350136901, 40926589509, 0, 0, 0, 0,
  0, 0, 0, 32373941334, 36946650198, 41391773814, 43774138486, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983061537, 0, 0, 0, 0,
  0, 2555814689, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2590327315
]⟩

private def group49_seed21 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20100615782935, group49_pathWords21, 3, [0, 2, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group49_pathWords21.checked 20100615782935 = true from checked_of_cells (cells := group49_pathCells21) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells22 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w31074, none, none, some w464, none, none,
  some w26, some w2, some w30278, none, some w977, some w453, none, some w50, none, none, none, none,
  some w30273, none, some w1038, some w279, none, some w56, none, none, none, none, some w27, none,
  some w3189, none, none, some w135, none, none, none, none, none, some w31, none, some w31452,
  some w834, some w32715, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, some w32699, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, some w27901,
  none, none, none, none, some w950, some w51, some w15, none, some w1445, some w2341, some w124, some w88,
  none, none, none, some w134, none, none, some w1446, some w1946, some w123, some w93, none, none,
  none, none, some w787, some w82, some w6470, some w27813, some w1315, some w29580, none, none, none, none,
  none, some w992, some w86, some w1422, some w3546, some w29579, none, none, none, none, none, none,
  some w1022, some w90, none, none, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w4118, none, some w936, none, none, none, none, none, none,
  none, none, none, some w1141
]
private def group49_pathWords22 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517849376065, 0, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 361106929810, 0, 517986402610, 581519358610,
  0, 728121033010, 0, 0, 0, 0, 361089234595, 0, 517986402595,
  581519354275, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517846836820, 0, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 581608550725, 654825431365, 714987417925, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 714375113095, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 36813038913,
  0, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 32374150162,
  36950065458, 40926265650, 45507564562, 0, 0, 0, 18630611475, 0, 0,
  32374150163, 36950065443, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 32365586004, 36350534420, 40926589460, 44686713620, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36350140741, 40926589253, 44686713157, 0, 0, 0,
  0, 0, 0, 32365548630, 36946711638, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2300659047, 0, 2736866663,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2736019064
]⟩

private def group49_seed22 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨20101119099407, group49_pathWords22, 3, [6, 7, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group49_pathWords22.checked 20101119099407 = true from checked_of_cells (cells := group49_pathCells22) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells23 : List (Option (WordWitness 10)) := [
  none, some w65, some w30127, some w3, none, none, none, none, some w443, none, none, none,
  some w26, some w2, none, none, some w624, some w1028, some w527, some w50, none, none, none, some w664,
  none, none, some w417, some w1135, some w31836, some w56, none, none, none, none, some w27, none,
  none, none, some w62, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w978, none,
  none, none, none, none, none, none, none, some w39, none, some w604, none, none,
  none, none, none, none, none, none, some w32281, none, none, none, none, none,
  none, none, none, none, none, some w32727, none, none, none, none, none, none,
  none, none, none, none, none, some w25865, some w130, some w4768, some w14, none, none, some w27531,
  none, some w1204, none, none, none, some w51, some w15, some w26678, none, some w1903, some w124, some w88,
  none, none, none, some w4769, some w3269, some w26668, none, some w1744, some w123, some w93, none, none,
  none, none, some w26495, some w82, none, some w7361, some w584, some w326, none, none, none, none,
  none, some w26938, some w86, none, some w1726, none, none, none, none, none, none, none,
  some w27481, some w1551, some w28931, some w29618, none, none, none, none, none, none, none, some w268,
  some w113, some w1144, none, none, none, none, none, none, none, none, some w28925, some w29603,
  none, none, none, none, none, none, none, none, none, some w29602, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w5764, none, none, none, none,
  some w611, none, none, none, none, none, none, none, none, none, some w8434
]
private def group49_pathWords23 : PathTable 10 := ⟨#[
  0, 153168078145, 217057813825, 298089816865, 0, 0, 0, 0, 662272697665,
  0, 0, 0, 251665994770, 298089816850, 0, 0, 508216715650, 591218950450,
  662251595650, 728121033010, 0, 0, 0, 298091905555, 0, 0, 508216641955,
  591218950435, 653393225635, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 662249698900, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 654885131350, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 728033740135, 0, 0,
  0, 0, 0, 0, 0, 0, 663410185000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 718958310025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10899383617, 15729124673, 18630744097, 23211909921, 0, 0, 34957911361,
  0, 43797407041, 0, 0, 0, 18630613554, 23211909906, 27180377986, 0,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18630744099, 23213998611, 27180304291,
  0, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23213998612,
  27793175060, 0, 34917217876, 41392043604, 43774408276, 0, 0, 0, 0,
  0, 27826594117, 32373940549, 0, 40930320709, 0, 0, 0, 0,
  0, 0, 0, 32908645462, 36409840726, 41465025622, 44965237846, 0, 0,
  0, 0, 0, 0, 0, 36946658663, 41391572327, 45501990247, 0,
  0, 0, 0, 0, 0, 0, 0, 41463136552, 44934894376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934894217, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1164411411, 0,
  0, 0, 0, 2557891603, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2558145044
]⟩

private def group49_seed23 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299609678351, group49_pathWords23, 3, [2, 3, 8]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group49_pathWords23.checked 22299609678351 = true from checked_of_cells (cells := group49_pathCells23) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells24 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w31218, some w147, some w32296, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w31217, some w28, some w32295, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w198, none,
  some w31881, none, none, none, none, none, none, none, some w5, none, some w126, none,
  none, none, none, none, none, none, none, some w6, some w247, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w26070, none, none, none, some w27502, some w837,
  some w28949, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w27503, some w1159, some w16, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w115,
  some w35, none, none, none, none, none, none, none, none, none, some w348, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2654, none,
  none, none, some w850, some w751, some w24703, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w10000, some w1223,
  some w10030, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w24239, some w1307, none, none, none, none, none, none, none,
  none, none, some w5222
]
private def group49_pathWords24 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 526542783025, 591218950705, 663444865585,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 526542782995,
  591218950675, 663444865555, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509115306565, 0, 654573769285, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 654885069910, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 662249428615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15695500321, 0, 0, 0, 32908923937, 36951184417,
  41465304097, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32908923939, 36951184419, 40926265875, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946724199, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589288, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 980833313, 0, 0, 0, 1988731681,
  2271560241, 2556928801, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2019901971, 2271560211, 2556772883, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2253661095, 2586985831, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586985832
]⟩

private def group49_seed24 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22299672592919, group49_pathWords24, 2, [0, 2, 6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group49_pathWords24.checked 22299672592919 = true from checked_of_cells (cells := group49_pathCells24) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells25 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w19664, none, some w464, none, none,
  some w26, some w2, none, some w19455, none, some w1028, none, some w50, none, none, none, none,
  none, some w19454, none, some w1135, none, some w56, none, none, none, none, some w27, none,
  none, some w1857, none, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, some w19660, some w978, some w19910,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, some w691, some w291, some w14, none, none, none,
  some w18802, none, none, none, some w950, some w51, some w15, none, some w1312, some w1903, some w124, some w88,
  none, none, none, some w134, some w18169, none, some w1166, some w1744, some w123, some w93, none, none,
  none, none, some w787, some w82, none, some w5271, some w4362, some w474, none, none, none, none,
  none, some w992, some w86, some w18648, some w1726, some w19185, none, none, none, none, none, none,
  some w1022, some w1551, some w4606, some w19184, none, none, none, none, none, none, none, some w904,
  some w113, some w838, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w19177, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w11140, some w1141, none, none, none, none, none, none, none, none,
  none, some w25395
]
private def group49_pathWords25 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 589008692545, 0,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 434886047890, 0, 591218950450,
  0, 728121033010, 0, 0, 0, 0, 0, 434884937635, 0,
  591218950435, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 588967999060, 0, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 582658233430, 654885131350, 719560315990, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13581641025, 18630611505, 23211909921, 0, 0, 0,
  39252878657, 0, 0, 0, 13226113170, 18630613554, 23211909906, 0, 31763544722,
  36951184402, 40926265650, 45507564562, 0, 0, 0, 18630611475, 22568077219, 0,
  31763540387, 36951184403, 40926265635, 45507564563, 0, 0, 0, 0, 23211877140,
  27793175060, 0, 36813043284, 39212185172, 43798525524, 0, 0, 0, 0,
  0, 27792650565, 32373940549, 36416139589, 40930320709, 44972519749, 0, 0, 0,
  0, 0, 0, 32365548630, 36409840726, 40930317398, 44972512342, 0, 0,
  0, 0, 0, 0, 0, 36812440935, 41391572327, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934894377, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450806392,
  2736019064, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808430889
]⟩

private def group49_seed25 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300142354959, group49_pathWords25, 3, [7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 14
  validPaths := (show group49_pathWords25.checked 22300142354959 = true from checked_of_cells (cells := group49_pathCells25) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells26 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, none, some w5617, none, some w117, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w28, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, some w5079, some w126, some w5096,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, some w89, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w153, some w150, some w116, some w14, none, none, some w837,
  some w7390, some w41, none, none, some w17, some w121, some w15, none, none, some w7917, none, some w456,
  none, none, none, none, none, none, none, some w1159, some w16, some w92, none, none,
  none, none, some w156, some w22, none, none, none, none, none, none, none, none,
  none, some w191, some w21, some w5831, some w583, some w5866, none, none, none, none, none, none,
  some w222, some w471, some w1068, some w6179, none, none, none, none, none, none, none, some w272,
  some w35, some w187, none, none, none, none, none, none, none, none, some w347, some w37,
  none, none, none, none, none, none, none, none, none, some w5295, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1942, some w612, some w926, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w1991, some w427, none, none, none, none, none, none, none, none,
  none, some w7289
]
private def group49_pathWords26 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 0, 589391352865, 0,
  702637560865, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  591218950675, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 582659155030, 654885069910, 719561237590, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 726673938040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754347825, 15442793505, 18630611745, 23211909921, 0, 0, 36951184417,
  39635538977, 45507564577, 0, 0, 15729124674, 18630611730, 23211909906, 0, 0,
  36836959554, 0, 43914847554, 0, 0, 0, 0, 0, 0,
  0, 36951184419, 40926265875, 45507564579, 0, 0, 0, 0, 23211880740,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27792708165, 32373936709, 36416197189, 40930316869, 44972577349, 0, 0, 0,
  0, 0, 0, 32366470230, 36409779286, 40930321494, 44972581974, 0, 0,
  0, 0, 0, 0, 0, 36827186535, 41390589287, 45417121127, 0,
  0, 0, 0, 0, 0, 0, 0, 39479170680, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  44934897977, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2301699158, 2586911830, 2838570070, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2468632184,
  2737067640, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2808431161
]⟩

private def group49_seed26 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨22300679225879, group49_pathWords26, 3, [5, 7, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group49_pathWords26.checked 22300679225879 = true from checked_of_cells (cells := group49_pathCells26) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells27 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w529, none, none, none, none, none, none,
  some w26, some w2, none, some w600, none, none, some w1277, some w50, none, none, none, some w476,
  none, none, none, none, some w1336, some w56, none, none, none, none, some w27, some w109,
  none, none, some w32327, some w580, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1518, some w399, none, none, none, none, some w1821, some w88,
  none, none, none, some w26103, none, none, none, none, some w28980, some w176, none, none,
  none, none, none, none, none, none, some w28981, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, some w9094, none, none,
  none, none, some w398, some w4554, none, none, none, some w2063, none, none, none, none,
  some w6410, some w12698, none, none, none, none, none, none, none, none, some w3132, some w25448,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2284
]
private def group49_pathWords27 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 444690801985, 0, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 0, 444690797650, 0, 0,
  663696523570, 728121033010, 0, 0, 0, 279800416675, 0, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 444690797140,
  0, 0, 663696515860, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 0, 0, 0,
  0, 41481032722, 45507564562, 0, 0, 0, 17487526051, 0, 0,
  0, 0, 41481032211, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 0, 41481032212, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 1164413490, 0, 0,
  0, 0, 2557891602, 2826327058, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 2557891091, 2826326547, 0, 0, 0, 0,
  0, 0, 0, 0, 2557891092, 2826326548, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2737137545
]⟩

private def group49_seed27 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651995279, group49_pathWords27, 2, [1, 2, 3, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 13
  validPaths := (show group49_pathWords27.checked 26697651995279 = true from checked_of_cells (cells := group49_pathCells27) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells28 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, some w634, none, none, none, none, none,
  some w26, some w2, some w698, none, some w793, none, some w1277, some w50, none, none, none, none,
  some w609, none, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, none, none,
  some w32317, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, some w27429, some w1067,
  some w28644, none, none, none, some w1518, some w399, some w15, none, some w27426, some w1273, some w1821, some w88,
  none, none, none, some w1173, some w26352, none, none, none, some w1850, some w93, none, none,
  none, none, some w1919, some w82, some w3402, some w266, some w28975, some w1451, none, none, none, none,
  none, some w2118, some w86, none, some w28973, some w1359, none, none, none, none, none, none,
  some w2120, some w90, some w1947, none, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w1230, some w5783, none, none, none, none, none, none, none,
  none, none, some w1966
]
private def group49_pathWords28 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 0, 517982995810, 0,
  663696523570, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 663696322885, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 32383329601, 36946732353,
  40973264193, 0, 0, 0, 15711228946, 18630615826, 23211909906, 0, 32383255906,
  36946658658, 41481032722, 45507564562, 0, 0, 0, 17488644515, 22567876771, 0,
  0, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 32383247956, 36946650708, 41481020180, 45507552020, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 41481019717, 45507551557, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 0, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2309165671, 2560823911, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2586912376
]⟩

private def group49_seed28 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697651997199, group49_pathWords28, 3, [6, 7, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group49_pathWords28.checked 26697651997199 = true from checked_of_cells (cells := group49_pathCells28) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells29 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, none, none, some w499, some w31991, none, none, none,
  some w26, some w2, none, some w636, none, some w549, some w1277, some w50, none, none, none, none,
  none, some w458, none, none, some w1336, some w56, none, none, none, none, some w27, none,
  none, some w97, some w2463, none, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, some w32310, some w506,
  none, none, none, none, none, none, none, some w39, some w1030, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w130, some w372, some w14, none, none, some w28212,
  some w1299, none, none, none, some w1518, some w399, some w15, some w26679, none, some w28208, some w1821, some w88,
  none, none, none, none, some w767, some w26666, none, none, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, some w3541, some w343, none, none, none, none, none,
  none, some w2118, some w86, some w284, some w28966, some w929, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w943, none, none, none, none, none, none, none, some w2124,
  some w113, none, none, none, none, none, none, none, none, none, some w337, some w114,
  none, none, none, none, none, none, none, none, none, some w197, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w312,
  none, none, some w398, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1165
]
private def group49_pathWords29 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 0, 0, 591147787585, 655572297025,
  0, 0, 0, 251665994770, 298089816850, 0, 434886056050, 0, 591146538610,
  663696523570, 728121033010, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 591146415700, 655570925140, 0, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 663692186710, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 15729124673, 18630615841, 23211909921, 0, 0, 37097006401,
  41391973697, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180378226, 0,
  37095757426, 41481032722, 45507564562, 0, 0, 0, 0, 22567946659, 27180300451,
  0, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 37095634516, 41390601812, 0, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 36946650981, 41480761669, 45507293509, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 45507286102, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390724728, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776305033, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1737073426,
  0, 0, 2557891602, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586973270
]⟩

private def group49_seed29 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26697652060687, group49_pathWords29, 3, [1, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group49_pathWords29.checked 26697652060687 = true from checked_of_cells (cells := group49_pathCells29) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells30 : List (Option (WordWitness 10)) := [
  none, some w65, some w30129, some w3, none, none, none, none, some w31777, some w464, none, none,
  some w26, some w2, none, none, some w30907, some w453, some w1277, some w50, none, none, none, some w3863,
  none, none, some w30904, some w279, some w1336, some w56, none, none, none, none, some w27, none,
  none, none, some w4651, some w135, none, none, none, none, none, some w31, none, none,
  none, none, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, some w1030, some w32749, none, none,
  none, none, none, none, none, none, some w47, some w411, none, none, none, none,
  none, none, none, none, none, some w32740, none, none, none, none, none, none,
  none, none, none, none, none, some w3140, some w691, some w372, some w14, none, none, none,
  none, none, none, none, some w1518, some w399, some w15, some w26680, some w1312, none, some w1821, some w88,
  none, none, none, some w134, some w7859, some w26670, some w1166, none, some w1850, some w93, none, none,
  none, none, some w1919, some w82, none, none, some w6488, some w474, none, none, none, none,
  none, some w2118, some w86, none, some w10256, some w588, none, none, none, none, none, none,
  some w2120, some w90, some w1947, some w29670, none, none, none, none, none, none, none, some w2124,
  some w113, some w29669, none, none, none, none, none, none, none, none, some w1002, some w114,
  none, none, none, none, none, none, none, none, none, some w29659, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w5228
]
private def group49_pathWords30 : PathTable 10 := ⟨#[
  0, 153168078145, 217340929345, 298089816865, 0, 0, 0, 0, 628047177025,
  700776408385, 0, 0, 251665994770, 298089816850, 0, 0, 508216715410, 581519358610,
  663696523570, 728121033010, 0, 0, 0, 298089878035, 0, 0, 508216645795,
  581519354275, 663696523555, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  0, 0, 627395032660, 700391650900, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 655571895655, 724007208295, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 723539727145,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9571886401, 13581641025, 18630615841, 23211909921, 0, 0, 0,
  0, 0, 0, 0, 15711228946, 18630615826, 23211909906, 27180378258, 31763544722,
  0, 41481032722, 45507564562, 0, 0, 0, 18630611475, 23211971091, 27180308643,
  31763540387, 0, 41481032723, 45507564563, 0, 0, 0, 0, 23211946516,
  27793175060, 0, 0, 39252948564, 43798525524, 0, 0, 0, 0,
  0, 27793760581, 32373940549, 0, 39212189541, 43774478181, 0, 0, 0,
  0, 0, 0, 32383308886, 36946711638, 40973243478, 45250450518, 0, 0,
  0, 0, 0, 0, 0, 37096605031, 41391572327, 45250332007, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 43789866616,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  45221232937, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2826327059
]⟩

private def group49_seed30 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26698188866063, group49_pathWords30, 3, [2, 9]⟩
  ears := ⟨#[

]⟩
  edges := 19
  validPaths := (show group49_pathWords30.checked 26698188866063 = true from checked_of_cells (cells := group49_pathCells30) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells31 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w19417, none, some w15583, some w70, some w15660, some w11, none, none,
  none, some w2, none, none, some w15582, some w69, some w15659, none, none, none, none, none,
  some w19416, none, none, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, none, none,
  some w19729, some w178, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w15010, some w320, some w1818,
  some w959, some w41, none, none, some w17, some w399, some w15, some w15009, some w328, some w903, some w28349, none,
  none, none, none, none, some w280, some w26904, none, none, some w16, some w465, none, none,
  none, none, some w581, some w22, none, none, none, none, none, none, none, none,
  none, some w720, some w21, none, some w18819, some w1168, none, none, none, none, none, none,
  some w763, some w23, some w756, some w918, none, none, none, none, none, none, none, some w927,
  some w35, none, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w2869, none, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w2381
]
private def group49_pathWords31 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371391545905, 0, 508225430305, 581519909665, 637105906465,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 508225430290, 581519909650,
  637105906450, 0, 0, 0, 0, 0, 371391545875, 0, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 636212643685, 700386477925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27189093153, 31764095777, 36344994353,
  41481032737, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 27189093138, 31764095762,
  36344994354, 39819119154, 0, 0, 0, 0, 0, 23211885075, 27794162195,
  0, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27793174820, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 39765837669, 43793352549, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43774154870, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450746657, 0, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2560823877
]⟩

private def group49_seed31 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26699799478807, group49_pathWords31, 3, [0, 4, 8]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group49_pathWords31.checked 26699799478807 = true from checked_of_cells (cells := group49_pathCells31) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells32 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, some w19506, none, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, some w19505, none, none, some w184, some w0, none, none, none, none, some w7, none,
  some w19551, some w172, some w19740, none, none, none, none, none, none, some w4, none, none,
  none, none, none, none, none, none, none, none, some w5, none, some w19736, some w301,
  none, none, none, none, none, none, none, some w6, some w256, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w596, some w505, some w372, some w14, some w18362, some w12914, some w350,
  some w13078, some w41, none, none, some w17, some w399, some w15, none, some w12913, some w360, some w13077, none,
  none, none, none, none, none, some w368, some w18523, none, some w16, some w465, none, none,
  none, none, some w581, some w18302, some w622, some w1284, some w18830, none, none, none, none, none,
  none, some w720, some w21, none, none, none, none, none, none, none, none, none,
  some w763, some w23, some w756, some w1377, none, none, none, none, none, none, none, some w927,
  some w35, some w1161, none, none, none, none, none, none, none, none, some w140, some w37,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w17366, none, none, some w193, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w612
]
private def group49_pathWords32 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 444706669105, 0, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 444706669075, 0,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  508308369700, 581525188900, 641687236900, 0, 0, 0, 0, 0, 0,
  444690797125, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 641058711670, 700386220150, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9754348081, 15711228961, 18630615841, 23211909921, 27794166817, 31769273121, 36345324321,
  40105452321, 45507564577, 0, 0, 15729124674, 18630615826, 23211909906, 0, 31769273106,
  36345324306, 40105452306, 0, 0, 0, 0, 0, 0, 27792851475,
  32389808659, 0, 40926265875, 45221233171, 0, 0, 0, 0, 23211946276,
  27272032548, 31769375012, 36345324324, 40105452324, 0, 0, 0, 0, 0,
  0, 27793756741, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32383247446, 36946650198, 40973182038, 43793094774, 0, 0,
  0, 0, 0, 0, 0, 37095621991, 41390589287, 43774138759, 0,
  0, 0, 0, 0, 0, 0, 0, 41391773304, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1704502049, 0,
  0, 2557891617, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2586911830
]⟩

private def group49_seed32 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26701946962455, group49_pathWords32, 3, [0, 5, 8]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group49_pathWords32.checked 26701946962455 = true from checked_of_cells (cells := group49_pathCells32) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells33 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, none, none, some w31186, none, some w460, some w11, none, none,
  none, some w2, none, none, none, none, none, none, none, none, none, none,
  none, none, some w31185, none, some w184, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w30982, some w68,
  some w31819, none, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, some w256, some w157, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, none, some w505, none, none, none, some w27439, none,
  some w959, some w41, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w297, none, some w16, some w465, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w35, some w1747, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w128, none, none,
  none, none, none, none, none, none, none, none, none, none, some w4531, none,
  none, none, some w24062, none, some w24614, some w2531, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w17468, none,
  some w4546, some w4321, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, some w1307, some w351, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w2530
]
private def group49_pathWords33 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 0, 0, 518238061105, 0, 663696523825,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 518238061075,
  0, 663696523795, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 509366964805, 581592879685, 646269047365, 0, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 655570912615, 700386208135, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15711228961, 0, 0, 0, 32389878817, 0,
  41481032737, 45507564577, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  32369885715, 0, 40926265875, 45221233171, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 41390589287, 43793082759, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43793082249, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 982930465, 0, 0, 0, 1989714721,
  0, 2524488481, 2826327073, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2023117859, 0, 2557891619, 2841985555, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2586985831, 2735883623,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2735883625
]⟩

private def group49_seed33 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨26706241929751, group49_pathWords33, 2, [0, 2, 6, 8, 9]⟩
  ears := ⟨#[

]⟩
  edges := 13
  validPaths := (show group49_pathWords33.checked 26706241929751 = true from checked_of_cells (cells := group49_pathCells33) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells34 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w884, some w634, none, none, some w11, none, none,
  some w26, some w2, some w285, some w661, some w793, none, none, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w0, none, none, none, none, some w27, some w344,
  some w4026, none, none, some w667, none, none, none, none, none, some w10402, some w6991, none,
  none, some w800, none, none, none, none, none, none, some w1955, none, none, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w971, none, none, some w14, some w1249, some w1690, none,
  none, none, none, none, none, none, some w15, some w1035, some w1413, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, some w400, some w11382, none, none, none, none, none, none, none, none, none,
  some w7355, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  some w1410, some w149, some w24143, none, none, none, none, none, none, none, some w829, some w312,
  some w5490, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212, some w6851, none, none, none, none, none,
  none, none, none, none, some w2326
]
private def group49_pathWords34 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801745, 517983069505, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797890, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690800980,
  517983069460, 0, 0, 728121021220, 0, 0, 0, 0, 0,
  444690801685, 517982995045, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 0, 0, 23211909921, 27793175105, 32373941329, 0,
  0, 0, 0, 0, 0, 0, 23211909906, 27793174850, 32373937474,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 27793175061, 32373941269, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373937190, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 1450744369, 1737073441, 2023371329,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  2023371074, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429, 2023371285, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371046
]⟩

private def group49_seed34 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558975071, group49_pathWords34, 2, [0, 1, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group49_pathWords34.checked 17901558975071 = true from checked_of_cells (cells := group49_pathCells34) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells35 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w529, some w634, none, none, some w11, none, none,
  some w26, some w2, some w285, some w600, some w793, none, none, some w50, none, none, none, some w476,
  some w609, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  some w72, none, none, some w580, none, none, none, none, none, some w2997, some w6991, none,
  none, some w800, none, none, none, none, none, none, some w4642, none, none, none,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, none, some w14, none, none, none,
  none, some w41, none, none, some w17, none, some w15, none, none, none, none, some w88,
  none, none, none, none, some w319, none, none, none, none, some w176, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, some w2655, none,
  some w1410, none, none, none, none, some w1119, none, none, some w4114, none, some w829, none,
  none, none, none, some w1760, none, none, none, none, some w11060, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group49_pathWords35 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690801985, 517983069505, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797650, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987860, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 517982995045, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 0, 23211909921, 0, 0, 0,
  0, 45507564577, 0, 0, 15729124674, 0, 23211909906, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 983070241, 0, 1450744369, 0, 0,
  0, 0, 2844222753, 0, 0, 983070290, 0, 1450744370, 0,
  0, 0, 0, 2844222786, 0, 0, 0, 0, 1382517155,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group49_seed35 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558975135, group49_pathWords35, 2, [0, 1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group49_pathWords35.checked 17901558975135 = true from checked_of_cells (cells := group49_pathCells35) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells36 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, none, none, none, none, none,
  some w26, some w2, some w698, some w600, some w793, none, none, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w6985,
  some w4026, none, none, some w580, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w4642, none, none, none,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w4576, some w1572, some w1067,
  none, some w1037, none, none, some w436, some w51, some w15, some w3274, some w1270, some w1273, some w124, some w88,
  none, none, none, some w1173, some w2073, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w7356, some w8554, some w1116, some w920, none, none, none, none,
  none, some w400, some w86, none, some w1288, some w2304, none, none, none, none, none, none,
  some w9274, some w5837, none, none, none, none, none, none, none, none, none, some w9313,
  some w7407, none, none, none, none, none, none, none, none, none, some w9352, some w6513,
  none, none, none, none, none, none, none, none, none, some w9377, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w4114, none, some w829, none,
  none, none, none, some w1641, none, none, none, none, some w11060, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6086
]
private def group49_pathWords36 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690801940,
  517983069460, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175121, 32373941569, 36946732353,
  0, 45507564081, 0, 0, 15729124626, 18630613554, 23211909906, 27793174866, 32373937234,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 21783611811, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941524, 36946732308, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 40926064965, 45507552021, 0, 0, 0,
  0, 0, 0, 32373937446, 36946658598, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946661991, 41390723687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390777976, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777157001, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 983070290, 0, 1450744370, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 1382517155,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221973
]⟩

private def group49_seed36 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558975183, group49_pathWords36, 3, [1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group49_pathWords36.checked 17901558975183 = true from checked_of_cells (cells := group49_pathCells36) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells37 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, some w100, some w19592, none, none, some w11, none, none,
  some w26, some w2, some w285, some w477, some w793, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, some w6991, none,
  none, some w19989, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, none, some w7845, some w1310, some w14, some w1249, some w281, some w18736,
  some w79, some w141, none, none, some w17, some w51, some w15, some w1035, some w851, some w1273, some w124, some w142,
  none, none, none, some w1173, some w319, none, none, none, some w16, some w7434, none, none,
  none, none, some w201, some w82, some w1620, some w4165, some w684, some w1451, none, none, none, none,
  none, some w239, some w86, some w9312, some w18893, some w919, none, none, none, none, none, none,
  some w7355, some w3843, none, none, none, none, none, none, none, none, none, some w7926,
  some w4817, none, none, none, none, none, none, none, none, none, some w9351, some w3685,
  none, none, none, none, none, none, none, none, none, some w9375, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group49_pathWords37 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 444690813985, 517983265345, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690813970, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517982995045, 0, 0, 728120836405, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15729123905, 17825307185, 23211909921, 27793175105, 32373953569, 36946928193,
  40926265905, 45507564321, 0, 0, 15729124674, 18630613554, 23211909906, 27793174850, 32373953554,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 17488644515, 22588918179, 0,
  0, 0, 40926265875, 45507552275, 0, 0, 0, 0, 23211909908,
  27793175060, 32373954084, 36946928148, 40926261780, 45507552020, 0, 0, 0, 0,
  0, 27793174853, 32373940549, 36946657893, 40926069045, 45507551541, 0, 0, 0,
  0, 0, 0, 32373937190, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946657895, 41394901607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390712440, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43776108425, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group49_seed37 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558975263, group49_pathWords37, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords37.checked 17901558975263 = true from checked_of_cells (cells := group49_pathCells37) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells38 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, none, none, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, none, none, some w50, none, none, none, some w1360,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, some w344,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w10103, some w130, some w139, some w14, some w2252, some w2751, some w1067,
  some w4603, some w141, none, none, some w436, some w51, some w15, some w3658, some w851, some w1273, some w124, some w142,
  none, none, none, some w1173, some w2073, none, none, none, some w123, some w93, none, none,
  none, none, some w201, some w82, some w895, some w4165, some w684, some w1451, none, none, none, none,
  none, some w400, some w86, none, some w1288, some w2304, none, none, none, none, none, none,
  some w10191, some w3843, none, none, none, none, none, none, none, none, none, some w10239,
  some w4817, none, none, none, none, none, none, none, none, none, some w10295, some w3685,
  none, none, none, none, none, none, none, none, none, some w10331, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  none, none, none, none, none, some w1815, none, none, none, none, none, none,
  none, none, none, some w1641
]
private def group49_pathWords38 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 0, 0, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 296661518755, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 444690800980,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10327008081, 15729124673, 18630613553, 23211909921, 27793175873, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 15729124626, 18630613554, 23211909906, 27793175826, 32373953554,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 17488644515, 21783611811, 0,
  0, 0, 40926265635, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946928148, 40926261780, 45507552020, 0, 0, 0, 0,
  0, 27793175061, 32373940549, 0, 40926064965, 45507552021, 0, 0, 0,
  0, 0, 0, 32373952806, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946907751, 41394901607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394710136, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43840071561, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 0, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222738
]⟩

private def group49_seed38 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558975311, group49_pathWords38, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 21
  validPaths := (show group49_pathWords38.checked 17901558975311 = true from checked_of_cells (cells := group49_pathCells38) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells39 : List (Option (WordWitness 10)) := [
  none, some w2905, some w3862, some w3, none, some w529, some w634, none, none, some w3205, none, none,
  some w26, some w2, some w698, some w477, some w793, none, none, some w50, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w3079,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, none, none,
  none, some w800, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, some w1972, some w2751, some w1067,
  some w4603, some w141, none, none, none, some w51, some w15, none, some w851, some w1273, some w124, some w142,
  none, none, none, some w1173, none, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w8524, some w4165, some w684, some w920, none, none, none, none,
  none, some w146, some w86, none, some w1288, some w919, none, none, none, none, none, none,
  some w159, some w3843, none, none, none, none, none, none, none, none, none, some w200,
  some w4817, none, none, none, none, none, none, none, none, none, some w234, some w3685,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  none, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, some w2207
]
private def group49_pathWords39 : PathTable 10 := ⟨#[
  0, 165232129345, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 0,
  728120833345, 0, 0, 251665994770, 298089816850, 361107130210, 444690813970, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690813460,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 0, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 27793175841, 32373954081, 36946732353,
  40926065985, 45507564321, 0, 0, 0, 18630613554, 23211909906, 0, 32373953554,
  36946658658, 40926265650, 45507564306, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373953044, 36946928148, 40926261780, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 40926064965, 45507551541, 0, 0, 0,
  0, 0, 0, 32373936726, 36946919718, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41394901607, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43843135096,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2844222770
]⟩

private def group49_seed39 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558975375, group49_pathWords39, 3, [0, 1, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group49_pathWords39.checked 17901558975375 = true from checked_of_cells (cells := group49_pathCells39) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells40 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, none, some w1558, none, none, some w13, none, none,
  none, some w2, some w4396, none, some w3562, none, none, some w12, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w31141, none,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w25769, none, some w139, some w14, some w448, some w8523, some w2123,
  some w80, some w41, none, none, some w17, some w6889, some w15, none, none, some w6484, some w85, some w204,
  none, none, none, some w2741, none, none, none, none, some w16, some w92, none, none,
  none, none, some w73, some w22, some w2291, some w1109, none, some w1506, none, none, none, none,
  none, some w87, some w21, some w28093, some w1709, some w1676, none, none, none, none, none, none,
  some w27394, some w23, none, none, none, none, none, none, none, none, none, some w28094,
  some w35, none, none, none, none, none, none, none, none, none, some w28760, some w37,
  none, none, none, none, none, none, none, none, none, some w29291, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w9966,
  some w1410, none, some w3513, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, some w515, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group49_pathWords40 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 0, 517983061345, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 361760323090, 0, 517983196690, 0,
  0, 728121033490, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517983183205, 0, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9725118305, 0, 18630613553, 23211909921, 27793175585, 32373949793, 36946724193,
  40926266145, 45507564577, 0, 0, 15729124674, 18162939410, 23211909906, 0, 0,
  36946859538, 40926266130, 45507564594, 0, 0, 0, 17740302755, 0, 0,
  0, 0, 40926265875, 45507564579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937748, 36946712148, 0, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946846053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373948950, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946846055, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41393723000, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43824277385, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183713, 1450744369, 0, 2023371809,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group49_seed40 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558974007, group49_pathWords40, 3, [0, 3, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 32
  validPaths := (show group49_pathWords40.checked 17901558974007 = true from checked_of_cells (cells := group49_pathCells40) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells41 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w634, none, none, none, none, none,
  some w26, some w2, some w730, some w600, some w793, none, none, some w50, none, none, none, some w5055,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w8039, none, none, some w580, none, none, none, none, none, some w31, some w9441, none,
  none, some w800, none, none, none, none, none, none, some w6993, none, none, none,
  none, none, none, none, none, none, none, some w7001, none, none, none, none,
  none, none, none, none, none, none, some w7009, none, none, none, none, none,
  none, none, none, none, none, some w7016, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1572, some w1067,
  none, some w1037, none, none, none, some w1540, some w15, none, some w1270, some w1273, some w124, some w88,
  none, none, none, some w1173, some w7854, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w11385, some w8553, some w1116, some w920, none, none, none, none,
  none, some w146, some w8519, some w9316, some w1288, some w4387, none, none, none, none, none, none,
  some w159, some w6931, none, none, none, none, none, none, none, none, none, some w200,
  some w6945, none, none, none, none, none, none, none, none, none, some w234, some w6960,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w2963, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7839
]
private def group49_pathWords41 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983069505, 0, 0,
  0, 0, 0, 251665994770, 298089816850, 361154255410, 444690797650, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 296913176995, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517983065620, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517983068485, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983065110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147647335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662269335160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700704712585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373941569, 36946732353,
  0, 45507564081, 0, 0, 0, 17556871730, 23211909906, 0, 32373937234,
  36946658658, 40926265650, 45507564562, 0, 0, 0, 17488644515, 22035270051, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373941780, 36946728468, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937701, 36946731333, 40926064965, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946727958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41391833447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43794044536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844221746, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221733
]⟩

private def group49_seed41 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558976143, group49_pathWords41, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 25
  validPaths := (show group49_pathWords41.checked 17901558976143 = true from checked_of_cells (cells := group49_pathCells41) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells42 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w133, none, some w1558, none, none, some w11, none, none,
  none, some w2, none, none, some w1117, none, none, none, none, none, none, some w5055,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w7463, none, none, some w8761, none, none, none, none, none, some w4, some w3561, none,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w1310, some w14, none, some w11384, some w2123,
  some w79, some w41, none, none, some w17, some w51, some w15, none, some w9276, some w1693, none, none,
  none, none, none, some w2741, some w7854, none, none, none, some w16, some w176, none, none,
  none, none, some w73, some w22, some w3985, some w11444, some w15298, some w1506, none, none, none, none,
  none, some w146, some w8519, some w4794, some w1709, some w4387, none, none, none, none, none, none,
  some w159, some w23, none, none, none, none, none, none, none, none, none, some w200,
  some w35, none, none, none, none, none, none, none, none, none, some w234, some w37,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, some w2655, none,
  some w1410, none, none, none, none, some w1119, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, some w11060, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w7839
]
private def group49_pathWords42 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 361422690865, 0, 517983061345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 0, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 296913176995, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517983003940, 0, 0, 728120767060, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 0, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 17825307185, 23211909921, 0, 32373941601, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18630613554, 23211909906, 0, 32373937746,
  36946666818, 0, 0, 0, 0, 0, 17740302755, 22035270051, 0,
  0, 0, 40926265875, 45507564051, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946666788, 40925999700, 45507547940, 0, 0, 0, 0,
  0, 27793174821, 32373937701, 36946666053, 40925999685, 45507547941, 0, 0, 0,
  0, 0, 0, 32373936726, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 983070241, 0, 1450744369, 0, 0,
  0, 0, 2844222753, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1382517155,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221733
]⟩

private def group49_seed42 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558976151, group49_pathWords42, 3, [0, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 17
  validPaths := (show group49_pathWords42.checked 17901558976151 = true from checked_of_cells (cells := group49_pathCells42) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells43 : List (Option (WordWitness 10)) := [
  none, some w65, some w3862, some w3, none, some w529, some w13352, none, none, some w3333, none, none,
  some w26, some w2, some w698, some w600, some w422, none, none, some w50, none, none, none, some w476,
  some w609, none, none, none, none, some w3890, none, none, none, none, some w27, some w109,
  some w2692, none, none, some w580, none, none, none, none, none, some w31, some w2835, none,
  none, some w374, none, none, none, none, none, none, some w4642, none, none, none,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w139, some w14, none, some w1673, some w15233,
  some w6150, some w1037, none, none, none, some w51, some w15, none, some w1270, some w607, some w124, some w88,
  none, none, none, some w1173, none, none, none, none, some w4368, some w176, none, none,
  none, none, some w201, some w82, some w3401, some w3996, some w1116, some w546, none, none, none, none,
  none, some w146, some w86, some w3540, some w564, some w897, none, none, none, none, none, none,
  some w159, some w5837, none, none, none, none, none, none, none, none, none, some w200,
  some w7407, none, none, none, none, none, none, none, none, none, some w234, some w6513,
  none, none, none, none, none, none, none, none, none, some w259, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group49_pathWords43 : PathTable 10 := ⟨#[
  0, 153168078145, 251665982785, 298089816865, 0, 444690801985, 517983315265, 0, 0,
  728120894785, 0, 0, 251665994770, 298089816850, 361107130210, 444690797650, 517983327250, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120841235, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517983314245, 0, 0, 728120893765, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18630613553, 23211909921, 0, 32373957921, 36946978113,
  40926127425, 45507564081, 0, 0, 0, 18630613554, 23211909906, 0, 32373937234,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 40926073875, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373957140, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946977093, 40926126405, 45507555621, 0, 0, 0,
  0, 0, 0, 32373936726, 36946658598, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650471, 41390723687, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390593656, 43776288376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774207881, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group49_seed43 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558979215, group49_pathWords43, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 22
  validPaths := (show group49_pathWords43.checked 17901558979215 = true from checked_of_cells (cells := group49_pathCells43) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells44 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w529, some w8040, none, none, some w11, none, none,
  some w26, some w2, some w136, some w600, some w6992, none, none, some w50, none, none, none, some w476,
  some w6974, none, none, none, none, some w0, none, none, none, none, some w27, some w109,
  some w1699, none, none, some w580, none, none, none, none, none, some w2997, some w833, none,
  none, some w7027, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w1249, some w1572, some w18731,
  some w79, some w41, none, none, some w1478, some w359, some w15, some w1035, some w1270, some w18725, some w124, some w88,
  none, none, none, some w522, some w5241, none, none, none, some w16, some w445, none, none,
  none, none, some w201, some w82, some w352, some w4599, some w1116, some w920, none, none, none, none,
  none, some w146, some w5261, some w2339, some w13111, some w9412, none, none, none, none, none, none,
  some w1420, some w2759, none, none, none, none, none, none, none, none, none, some w1645,
  some w2896, none, none, none, none, none, none, none, none, none, some w1768, some w3292,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11240
]
private def group49_pathWords44 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 444690801985, 517983065665, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517982996050, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 352529648035, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987620, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690797605, 517983048805, 0, 0, 728120955685, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175105, 32373941569, 36946728513,
  40926265905, 45507564577, 0, 0, 15729124370, 18916942610, 23211909906, 27793174850, 32373937234,
  36946658898, 40926265650, 45507564562, 0, 0, 0, 17807411619, 22085601699, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946650468, 40926257940, 45507564052, 0, 0, 0, 0,
  0, 27793174821, 32373937189, 36946711653, 40926188325, 45507559717, 0, 0, 0,
  0, 0, 0, 32373940550, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222501
]⟩

private def group49_seed44 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558981279, group49_pathWords44, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group49_pathWords44.checked 17901558981279 = true from checked_of_cells (cells := group49_pathCells44) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells45 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w989, some w15607, none, none, some w13, none, none,
  some w26, some w2, some w136, some w600, some w6992, none, none, some w12, none, none, none, some w476,
  some w6974, none, none, none, none, some w4664, none, none, none, none, some w27, some w109,
  some w1699, none, none, some w580, none, none, none, none, none, some w2307, some w833, none,
  none, some w15779, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w359, some w15, some w1845, some w1270, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, some w82, some w352, none, none, none, none, none, none, none,
  none, some w146, some w7357, none, none, none, none, none, none, none, none, none,
  some w1420, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3257, some w829, some w312,
  some w6399, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w1569, some w1685, none, none, none,
  none, none, none, none, none, some w1787, some w2282, none, none, none, none, none,
  none, none, none, none, some w12554
]
private def group49_pathWords45 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690810145, 517983200545, 0, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517982996050, 0,
  0, 728121033490, 0, 0, 0, 279800416675, 352529648035, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987620, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690809125, 517983048805, 0, 0, 728120963365, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 18916942610, 23211909906, 27793175570, 32373937234,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32373948709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1182308914, 1450744370, 1737073426,
  2023371794, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073428, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 2023371045, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371078
]⟩

private def group49_seed45 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558981295, group49_pathWords45, 2, [1, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords45.checked 17901558981295 = true from checked_of_cells (cells := group49_pathCells45) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells46 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w989, some w15607, none, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, none, some w1113, none, none, none, none, none, some w4, some w211, none,
  none, some w15779, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, some w448, some w1644, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, some w352, none, none, none, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w321, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6386,
  some w1410, some w149, some w3513, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, some w472, some w515, none, none, none,
  none, none, none, none, none, some w1787, some w2282, none, none, none, none, none,
  none, none, none, none, some w4968
]
private def group49_pathWords46 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 444690810145, 517983200545, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 0, 728121024820, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120963365, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 27793175585, 32373949729, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308913, 1450744369, 1737073441, 2023371809,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 2023371045, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371334
]⟩

private def group49_seed46 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558981303, group49_pathWords46, 2, [0, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords46.checked 17901558981303 = true from checked_of_cells (cells := group49_pathCells46) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells47 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w884, some w19589, none, none, some w11, none, none,
  some w7438, some w2, some w136, some w661, some w13350, none, none, some w8095, none, none, none, some w1026,
  some w13283, none, none, none, none, some w0, none, none, none, none, some w7, some w2832,
  some w5072, none, none, some w667, none, none, none, none, none, some w4, some w211, none,
  none, some w13498, none, none, none, none, none, none, some w31139, none, none, none,
  none, none, none, none, none, none, none, some w31638, none, none, none, none,
  none, none, none, none, none, none, some w32076, none, none, none, none, none,
  none, none, none, none, none, some w32487, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w4576, some w1690, some w28081,
  some w79, some w41, none, none, some w436, some w359, some w15, some w3274, some w1413, some w28067, some w15303, some w8644,
  none, none, none, some w522, some w5241, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w6921, some w11445, some w1225, some w1131, none, none, none, none,
  none, some w400, some w21, some w871, some w18897, some w13263, none, none, none, none, none, none,
  some w321, some w28062, none, none, none, none, none, none, none, none, none, some w376,
  some w28703, none, none, none, none, none, none, none, none, none, some w509, some w29158,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11240
]
private def group49_pathWords47 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 444690801745, 517983061585, 0, 0,
  728121033265, 0, 0, 251665990930, 298089816850, 362514326290, 444690797890, 517983000130, 0,
  0, 728120971570, 0, 0, 0, 283826948515, 348503116195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797860,
  517983049060, 0, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959765, 0, 0, 0, 0,
  0, 0, 517982999110, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146591335, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252439160, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700434376585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175121, 32373941329, 36946724433,
  40926265905, 45507564577, 0, 0, 15729124626, 18916942610, 23211909906, 27793174866, 32373937474,
  36946662978, 40926204210, 45507560722, 0, 0, 0, 17807411619, 22085601699, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937444, 36946711908, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373936709, 36946650213, 40926192405, 45507559957, 0, 0, 0,
  0, 0, 0, 32373936710, 36946661958, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390777447, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43777148536,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222501
]⟩

private def group49_seed47 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558981335, group49_pathWords47, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 33
  validPaths := (show group49_pathWords47.checked 17901558981335 = true from checked_of_cells (cells := group49_pathCells47) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells48 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, none, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w448, some w281, some w7379,
  some w80, some w1275, none, none, some w17, some w359, some w15, some w373, some w6922, none, some w85, some w1349,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w871, some w5031, some w4388, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6386,
  some w1410, none, none, none, none, some w1843, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1724, none, none, none, none, some w3139,
  none, none, none, none, none, none, none, none, none, some w14858
]
private def group49_pathWords48 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175585, 32373953569, 36946928673,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32373954114,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926191925, 45507559989, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308913, 1450744369, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450744372, 0, 0, 0, 0, 2844222772, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222517
]⟩

private def group49_seed48 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558981431, group49_pathWords48, 3, [0, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group49_pathWords48.checked 17901558981431 = true from checked_of_cells (cells := group49_pathCells48) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells49 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w529, some w8040, none, none, some w2624, none, none,
  some w26, some w2, some w136, some w477, some w9442, none, none, some w2623, none, none, none, some w476,
  some w6974, none, none, none, none, some w4664, none, none, none, none, some w27, some w3079,
  some w1699, none, none, some w397, none, none, none, none, none, some w31, some w833, none,
  none, some w7027, none, none, none, none, none, none, some w31144, none, none, none,
  none, none, none, none, none, none, none, some w31671, none, none, none, none,
  none, none, none, none, none, none, some w32144, none, none, none, none, none,
  none, none, none, none, none, some w32574, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, some w1972, some w1572, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, some w82, some w8524, none, none, none, none, none, none, none,
  none, some w146, some w86, none, none, none, none, none, none, none, none, none,
  some w1420, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6386,
  some w1410, some w149, some w7788, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9100, some w1569, some w1685, none, none, none,
  none, none, none, none, none, some w1787, some w2282, none, none, none, none, none,
  none, none, none, none, some w12554
]
private def group49_pathWords49 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690801985, 517983065665, 0, 0,
  728120972065, 0, 0, 251665994770, 298089816850, 362514326290, 444690813970, 517983265810, 0,
  0, 728120972050, 0, 0, 0, 279800416675, 352529648035, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 444690813460,
  517982987620, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517983048805, 0, 0, 728120955685, 0, 0, 0, 0,
  0, 0, 517983248710, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150584935, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662316336760, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701456738185,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 27793175841, 32373941569, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  27793175060, 32373953044, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373940550, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308913, 1450744369, 1737073441, 2023372065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619172, 1737073428, 2023371284, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 2023371045, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371078
]⟩

private def group49_seed49 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558981519, group49_pathWords49, 2, [0, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords49.checked 17901558981519 = true from checked_of_cells (cells := group49_pathCells49) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells50 : List (Option (WordWitness 10)) := [
  none, some w1452, some w1, some w3, some w137, some w100, some w3873, none, none, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w109,
  some w1699, none, none, some w67, none, none, none, none, none, some w4, some w211, none,
  none, some w3012, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w340, some w14, some w1972, some w281, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w73, some w22, some w352, none, none, none, none, none, none, none,
  none, some w146, some w21, none, none, none, none, none, none, none, none, none,
  some w321, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w6386,
  some w1410, some w149, some w7788, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9100, some w472, some w515, none, none, none,
  none, none, none, none, none, some w1787, some w2282, none, none, none, none, none,
  none, none, none, none, some w4968
]
private def group49_pathWords50 : PathTable 10 := ⟨#[
  0, 160096098865, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 0, 0,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690797140,
  517982987620, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 18916942625, 23211909921, 27793175841, 32373953569, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909924,
  27793174820, 32373936724, 0, 0, 0, 0, 0, 0, 0,
  0, 27793174821, 32373936709, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 32373936710, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1182308913, 1450744369, 1737073441, 2023372065,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619172, 1737073444, 2023371044, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073445, 2023371045, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2023371334
]⟩

private def group49_seed50 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558981527, group49_pathWords50, 2, [0, 3, 4, 5, 6]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords50.checked 17901558981527 = true from checked_of_cells (cells := group49_pathCells50) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells51 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w634, none, none, some w11, none, none,
  some w26, some w2, some w136, none, some w793, none, none, some w50, none, none, none, none,
  some w609, none, none, none, none, some w0, none, none, none, none, some w27, none,
  some w72, none, none, none, none, none, none, none, none, some w31, some w1244, none,
  none, some w800, none, none, none, none, none, none, some w34, none, none, none,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, none, some w14, none, none, none,
  none, some w41, none, none, some w1478, none, some w15, none, none, none, none, some w88,
  none, none, none, none, some w319, none, none, none, none, some w445, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w1359, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, some w2655, none,
  some w1410, none, none, none, none, some w1843, none, none, some w11050, none, some w829, none,
  none, none, none, some w2964, none, none, none, none, some w8383, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group49_pathWords51 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983069505, 0, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 362514326290, 0, 517982995810, 0,
  0, 728121033010, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 0, 0, 728120832325, 0, 0, 0, 0,
  0, 0, 517983048790, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 0, 23211909921, 0, 0, 0,
  0, 45507564577, 0, 0, 15729124370, 0, 23211909906, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 0, 45507559955, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507551557, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 983070241, 0, 1450744369, 0, 0,
  0, 0, 2844222497, 0, 0, 983070274, 0, 1450744370, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 1416071587,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group49_seed51 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558983199, group49_pathWords51, 2, [0, 1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords51.checked 17901558983199 = true from checked_of_cells (cells := group49_pathCells51) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells52 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w431, none, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, none,
  none, some w154, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w448, some w18502, some w1286,
  some w80, some w1275, none, none, some w17, some w359, some w15, none, some w1387, none, some w85, some w1349,
  none, none, none, none, some w319, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, none, some w1196, none, none, none, none,
  none, some w87, some w21, some w2813, some w1182, some w2128, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  some w1410, none, none, none, none, some w1843, none, none, none, none, some w829, none,
  none, none, none, some w8466, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w1896
]
private def group49_pathWords52 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983196705, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 0, 728120824645, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175585, 32373949985, 36946859553,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373949794,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 0, 45507551540, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 40926057285, 45507552069, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 1450744369, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222514, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222021
]⟩

private def group49_seed52 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558983223, group49_pathWords52, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 35
  validPaths := (show group49_pathWords52.checked 17901558983223 = true from checked_of_cells (cells := group49_pathCells52) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells53 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w884, some w15606, none, none, some w11, none, none,
  some w7438, some w2, some w136, some w661, some w13350, none, none, some w8095, none, none, none, some w1360,
  some w13283, none, none, none, none, some w0, none, none, none, none, some w7, some w344,
  some w2182, none, none, some w667, none, none, none, none, none, some w4, some w1244, none,
  none, some w13498, none, none, none, none, none, none, some w1955, none, none, none,
  none, none, none, none, none, none, none, some w1957, none, none, none, none,
  none, none, none, none, none, none, some w1958, none, none, none, none, none,
  none, none, none, none, none, some w1959, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, none, some w14, none, none, none,
  none, some w41, none, none, some w436, none, some w15, none, none, none, none, some w8644,
  none, none, none, none, some w2073, none, none, none, none, some w445, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w13263, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, some w2655, none,
  some w1410, none, none, none, none, some w1843, none, none, some w11050, none, some w829, none,
  none, none, none, some w1641, none, none, none, none, some w8383, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w6086
]
private def group49_pathWords53 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690801745, 517983069265, 0, 0,
  728121033265, 0, 0, 251665990930, 298089816850, 362514326290, 444690797890, 517983000130, 0,
  0, 728120971570, 0, 0, 0, 296661518755, 348503116195, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 444690800980,
  517983000100, 0, 0, 728121021220, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 0, 728120959765, 0, 0, 0, 0,
  0, 0, 517982999590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146599015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662252562040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700436342665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 0, 23211909921, 0, 0, 0,
  0, 45507564577, 0, 0, 15729124626, 0, 23211909906, 0, 0,
  0, 0, 45507560722, 0, 0, 0, 0, 21783611811, 0,
  0, 0, 0, 45507559955, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507559957, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 983070241, 0, 1450744369, 0, 0,
  0, 0, 2844222497, 0, 0, 983070274, 0, 1450744370, 0,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 1416071587,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844221973
]⟩

private def group49_seed53 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558983255, group49_pathWords53, 2, [0, 1, 2, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords53.checked 17901558983255 = true from checked_of_cells (cells := group49_pathCells53) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells54 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w529, some w634, none, none, some w5635, none, none,
  some w26, some w2, some w136, some w600, some w6992, none, none, some w50, none, none, none, some w476,
  some w609, none, none, none, none, some w4664, none, none, none, none, some w27, some w109,
  some w72, none, none, some w580, none, none, none, none, none, some w31, some w31138, none,
  none, some w7027, none, none, none, none, none, none, some w4642, none, none, none,
  none, none, none, none, none, none, none, some w5081, none, none, none, none,
  none, none, none, none, none, none, some w5085, none, none, none, none, none,
  none, none, none, none, none, some w5091, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w340, none, none, none, none,
  none, some w8645, none, none, some w1478, some w359, none, none, none, none, none, some w88,
  none, none, none, some w1173, none, none, none, none, none, some w176, none, none,
  none, none, none, none, none, none, none, some w920, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, some w2655, some w6386,
  none, none, none, none, none, some w1119, none, none, some w4114, some w3257, none, none,
  none, none, none, some w2964, none, none, none, some w2063, none, none, none, none,
  none, some w2115, none, none, none, none, none, none, none, none, none, some w5514
]
private def group49_pathWords54 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690801985, 517983069505, 0, 0,
  728120971825, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517982996050, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 361086028195, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 444690797140,
  517982987860, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517982996005, 0, 0, 728120955685, 0, 0, 0, 0,
  0, 0, 517982995750, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146537575, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662251579000, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700420614025,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18916942625, 0, 0, 0, 0,
  0, 45507560737, 0, 0, 15729124370, 18916942610, 0, 0, 0,
  0, 0, 45507564562, 0, 0, 0, 17488644515, 0, 0,
  0, 0, 0, 45507564051, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45507564052, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 983070241, 1182308913, 0, 0, 0,
  0, 0, 2844222753, 0, 0, 983070290, 1182308914, 0, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 1164413347, 0,
  0, 0, 0, 0, 2844221971, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2844221972
]⟩

private def group49_seed54 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558983311, group49_pathWords54, 2, [0, 1, 2, 3, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords54.checked 17901558983311 = true from checked_of_cells (cells := group49_pathCells54) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells55 : List (Option (WordWitness 10)) := [
  none, some w2905, none, some w3, some w137, none, some w31145, none, none, some w2624, none, none,
  some w26, some w2, some w136, some w477, some w9442, none, none, some w2623, none, none, none, none,
  some w609, none, none, none, none, some w56, none, none, none, none, some w27, none,
  some w2909, none, none, some w397, none, none, none, none, none, some w31, some w1244, none,
  none, some w11788, none, none, none, none, none, none, some w2772, none, none, none,
  none, none, none, none, none, none, none, some w2915, none, none, none, none,
  none, none, none, none, none, none, some w2922, none, none, none, none, none,
  none, none, none, none, none, some w2925, none, none, none, none, none, none,
  none, none, none, none, none, some w2876, none, some w340, some w14, none, none, none,
  none, some w141, none, none, none, some w359, some w15, none, none, none, none, some w142,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some w201, none, none, none, none, some w1451, none, none, none, none,
  none, none, none, none, none, some w919, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, some w6386,
  some w1410, none, none, none, none, some w1815, none, none, none, some w3257, some w829, none,
  none, none, none, some w2964, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w9100, none, none, none, none, some w5514,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group49_pathWords55 : PathTable 10 := ⟨#[
  0, 165232129345, 0, 298089816865, 362514326305, 0, 517983258145, 0, 0,
  728120972065, 0, 0, 251665994770, 298089816850, 362514326290, 444690813970, 517983265810, 0,
  0, 728120972050, 0, 0, 0, 0, 361086028195, 0, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 0,
  517983265300, 0, 0, 728121029140, 0, 0, 0, 0, 0,
  444690800965, 517982987845, 0, 0, 728120955445, 0, 0, 0, 0,
  0, 0, 517983256870, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591150715495, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662318425720, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701490161545,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004865, 0, 18916942625, 23211909921, 0, 0, 0,
  0, 45507564321, 0, 0, 0, 18916942610, 23211909906, 0, 0,
  0, 0, 45507564306, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 23211909908,
  0, 0, 0, 0, 45507552020, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45507551541, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 1182308913, 1450744369, 0, 0,
  0, 0, 2844222001, 0, 0, 0, 1182308914, 1450744370, 0,
  0, 0, 0, 2844222482, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1403619172, 0, 0, 0, 0, 2844221972, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group49_seed55 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558983439, group49_pathWords55, 2, [0, 1, 3, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 28
  validPaths := (show group49_pathWords55.checked 17901558983439 = true from checked_of_cells (cells := group49_pathCells55) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells56 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, some w100, some w3873, none, none, some w2624, none, none,
  none, some w2, some w136, none, none, none, none, some w2623, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, some w67, none, none, none, none, none, some w4, some w1244, none,
  none, some w3012, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w281, some w7379,
  some w5032, some w141, none, none, some w17, some w359, some w15, some w373, some w6922, none, some w4807, some w142,
  none, none, none, none, some w319, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w1620, some w266, some w162, some w365, none, none, none, none,
  none, some w87, some w21, some w2813, some w5031, some w919, none, none, none, none, none, none,
  some w1283, some w23, none, none, none, none, none, none, none, none, none, some w1468,
  some w35, none, none, none, none, none, none, none, none, none, some w1711, some w37,
  none, none, none, none, none, none, none, none, none, some w1874, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  some w1410, none, none, none, none, some w1843, none, none, none, none, some w829, none,
  none, none, none, some w2207, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w3520
]
private def group49_pathWords56 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 444690813985, 517983265825, 0, 0,
  728120972065, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728120972050, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 728121028900, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 0, 728120959285, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373953569, 36946928673,
  40926204705, 45507564321, 0, 0, 15729124674, 18916942610, 23211909906, 27793175874, 32373954114,
  0, 40926204690, 45507564306, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373954084, 36946650708, 40926261540, 45507564324, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 40926191925, 45507551541, 0, 0, 0,
  0, 0, 0, 32373953574, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946920039, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41394906744, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43843217289, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 1450744369, 0, 0,
  0, 0, 2844222497, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222770, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222005
]⟩

private def group49_seed56 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558983447, group49_pathWords56, 3, [0, 1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 38
  validPaths := (show group49_pathWords56.checked 17901558983447 = true from checked_of_cells (cells := group49_pathCells56) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells57 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w1558, none, none, some w11, none, none,
  none, some w2, some w136, none, some w1117, none, none, none, none, none, none, none,
  some w1252, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w401, none, none, none, none, none, none, none, none, some w4, some w3561, none,
  none, some w1177, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w11383, some w2123,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w9275, some w1693, none, none,
  none, none, none, some w2741, some w319, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w3985, some w1109, none, some w1506, none, none, none, none,
  none, some w87, some w21, some w4794, some w1709, some w1676, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, some w3051, none, none,
  some w1410, none, some w10008, none, none, none, none, none, none, none, some w829, none,
  some w14606, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group49_pathWords57 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983061345, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 517983003970, 0,
  0, 0, 0, 0, 0, 0, 361337686435, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517983049300, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517983003205, 0, 0, 728120767045, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373941345, 36946724193,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373937730,
  36946666818, 0, 0, 0, 0, 0, 17740302755, 22588918179, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373937700, 36946712148, 0, 45507547940, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946666053, 40925999685, 45507547717, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 645438001, 0, 0, 1450744369, 0, 2023371361,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  2023371106, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group49_seed57 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558984215, group49_pathWords57, 3, [0, 1, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 24
  validPaths := (show group49_pathWords57.checked 17901558984215 = true from checked_of_cells (cells := group49_pathCells57) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells58 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w13, none, none,
  none, some w2, some w136, none, none, none, none, some w12, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  none, none, none, none, none, none, none, none, none, some w4, some w211, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, some w448, some w2211, some w188,
  some w80, some w1275, none, none, some w17, some w359, some w15, none, some w254, none, some w85, some w1349,
  none, none, none, none, none, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, none, none, none, some w165, none, none, none, none,
  none, some w87, some w21, some w871, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, none, none, none, some w244, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4131
]
private def group49_pathWords58 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033505, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 728121033490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987365, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 27793175585, 32373957665, 36946990113,
  40926266145, 45507560225, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 40926266130, 45507560210, 0, 0, 0, 0, 0, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 0, 0, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650213, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 0,
  0, 0, 2844222241, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222277
]⟩

private def group49_seed58 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558985271, group49_pathWords58, 3, [0, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group49_pathWords58.checked 17901558985271 = true from checked_of_cells (cells := group49_pathCells58) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells59 : List (Option (WordWitness 10)) := [
  none, some w1452, some w4628, some w3, some w137, some w529, some w31147, none, none, some w5635, none, none,
  some w26, some w2, some w136, some w600, some w422, none, none, some w50, none, none, none, some w476,
  some w6974, none, none, none, none, some w4664, none, none, none, none, some w27, some w109,
  some w2692, none, none, some w580, none, none, none, none, none, some w31, some w31146, none,
  none, some w7027, none, none, none, none, none, none, some w1454, none, none, none,
  none, none, none, none, none, none, none, some w1529, none, none, none, none,
  none, none, none, none, none, none, some w1512, none, none, none, none, none,
  none, none, none, none, none, some w1532, none, none, none, none, none, none,
  none, none, none, none, none, some w226, some w213, some w340, some w14, none, some w1673, some w28112,
  some w13112, some w8645, none, none, some w1478, some w359, some w15, none, some w7358, some w607, some w124, some w88,
  none, none, none, none, none, none, none, none, some w7944, some w176, none, none,
  none, none, some w201, some w82, some w352, some w3996, some w1116, some w546, none, none, none, none,
  none, some w146, some w86, some w28111, some w13111, some w897, none, none, none, none, none, none,
  some w1420, some w2759, none, none, none, none, none, none, none, none, none, some w1645,
  some w2896, none, none, none, none, none, none, none, none, none, some w1768, some w3292,
  none, none, none, none, none, none, none, none, none, some w1624, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, none,
  none, none, none, some w806, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w4326
]
private def group49_pathWords59 : PathTable 10 := ⟨#[
  0, 160096098865, 251665990945, 298089816865, 362514326305, 444690801985, 517983323425, 0, 0,
  728120971825, 0, 0, 251665994770, 298089816850, 362514326290, 444690797650, 517983327250, 0,
  0, 728121033010, 0, 0, 0, 279800416675, 352529648035, 0, 0,
  0, 0, 728120971795, 0, 0, 0, 0, 371390558740, 444690797140,
  517983326740, 0, 0, 728121025300, 0, 0, 0, 0, 0,
  444690800965, 517983322405, 0, 0, 728120955685, 0, 0, 0, 0,
  0, 0, 517982987590, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146407015, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249490040, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700387190665,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10040678961, 15729124641, 18916942625, 23211909921, 0, 32373957921, 36946986273,
  40926204465, 45507560737, 0, 0, 15729124370, 18916942610, 23211909906, 0, 32373957650,
  36946990098, 40926265650, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 40926204435, 45507564051, 0, 0, 0, 0, 23211909908,
  27793175060, 32373936724, 36946989588, 40926257940, 45507555860, 0, 0, 0, 0,
  0, 27793174821, 32373940549, 36946985253, 40926188325, 45507555621, 0, 0, 0,
  0, 0, 0, 32373940550, 36946650438, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946711655, 41390593127, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41391572600, 43774199416,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43789870985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 0,
  0, 0, 0, 2844222226, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2844222245
]⟩

private def group49_seed59 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558985359, group49_pathWords59, 3, [1, 4, 9]⟩
  ears := ⟨#[

]⟩
  edges := 27
  validPaths := (show group49_pathWords59.checked 17901558985359 = true from checked_of_cells (cells := group49_pathCells59) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells60 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w137, none, some w59, none, none, some w11, none, none,
  none, some w2, some w136, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w0, none, none, none, none, some w7, none,
  some w72, none, none, none, none, none, none, none, none, some w4, some w1244, none,
  none, some w18, none, none, none, none, none, none, some w5, none, none, none,
  none, none, none, none, none, none, none, some w6, none, none, none, none,
  none, none, none, none, none, none, some w8, none, none, none, none, none,
  none, none, none, none, none, some w10, none, none, none, none, none, none,
  none, none, none, none, none, some w617, some w599, some w340, some w14, none, some w2211, some w188,
  some w79, some w41, none, none, some w17, some w359, some w15, none, some w254, none, none, none,
  none, none, none, none, some w319, none, none, none, some w16, some w445, none, none,
  none, none, some w73, some w22, some w582, some w266, none, some w165, none, none, none, none,
  none, some w87, some w21, some w2813, some w160, some w475, none, none, none, none, none, none,
  some w321, some w23, none, none, none, none, none, none, none, none, none, some w376,
  some w35, none, none, none, none, none, none, none, none, none, some w509, some w37,
  none, none, none, none, none, none, none, none, none, some w574, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some w1410, none, some w6400, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some w1139
]
private def group49_pathWords60 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 362514326305, 0, 517983327265, 0, 0,
  728121033265, 0, 0, 0, 298089816850, 362514326290, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 0,
  517982987860, 0, 0, 0, 0, 0, 0, 0, 0,
  444690797125, 517982987845, 0, 0, 728120889925, 0, 0, 0, 0,
  0, 0, 517982987350, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 591146403175, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662249428600, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700386207625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9772243505, 15729124385, 18916942625, 23211909921, 0, 32373957665, 36946990113,
  40926265905, 45507564577, 0, 0, 15729124674, 18916942610, 23211909906, 0, 32373957954,
  0, 0, 0, 0, 0, 0, 0, 22588918179, 0,
  0, 0, 40926265875, 45507559955, 0, 0, 0, 0, 23211909924,
  27793174820, 32373941844, 36946650708, 0, 45507555620, 0, 0, 0, 0,
  0, 27793175109, 32373936709, 36946650693, 40926122565, 45507555909, 0, 0, 0,
  0, 0, 0, 32373936710, 36946650198, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 36946650215, 41390589287, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390589560, 43774137976,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43774142345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1450744369, 0, 2023372321,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 2023371333
]⟩

private def group49_seed60 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901558987287, group49_pathWords60, 3, [0, 4, 6]⟩
  ears := ⟨#[

]⟩
  edges := 15
  validPaths := (show group49_pathWords60.checked 17901558987287 = true from checked_of_cells (cells := group49_pathCells60) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells61 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w296, some w182, none, some w499, none, some w11, none, none,
  some w26, some w2, some w285, some w661, none, some w549, none, some w50, none, none, none, some w1026,
  none, some w458, none, none, none, some w0, none, none, none, none, some w27, some w6191,
  none, some w3311, none, some w667, none, none, none, none, none, some w10402, none, some w4414,
  none, none, none, none, none, none, none, none, some w11699, some w5619, none, some w506,
  none, none, none, none, none, none, none, some w11720, none, none, none, none,
  none, none, none, none, none, none, some w11748, none, none, none, none, none,
  none, none, none, none, none, some w11762, none, none, none, none, none, none,
  none, none, none, none, none, some w971, some w130, some w139, some w14, some w1249, some w1690, some w4359,
  some w79, some w41, none, none, some w436, some w51, some w15, some w1035, some w1413, some w3842, some w124, some w88,
  none, none, none, some w2742, some w767, some w2885, none, none, some w16, some w93, none, none,
  none, none, some w201, some w82, some w895, some w407, some w6502, some w1131, none, none, none, none,
  none, some w400, some w11382, some w284, some w7405, some w929, none, none, none, none, none, none,
  some w479, some w13034, some w774, some w2903, none, none, none, none, none, none, none, some w6138,
  some w13129, none, none, none, none, none, none, none, none, none, some w6500, some w13179,
  none, none, none, none, none, none, none, none, none, some w6514, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, some w829, some w312,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some w5212
]
private def group49_pathWords61 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390558785, 434906896945, 0, 591147787585, 0,
  728121033265, 0, 0, 251665994770, 298089816850, 371390558530, 444690797890, 0, 591146538610,
  0, 728121033010, 0, 0, 0, 283826948515, 0, 434884807075, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558740, 434121574180,
  0, 591147787540, 0, 728121021220, 0, 0, 0, 0, 0,
  444690801685, 0, 591146526565, 0, 0, 0, 0, 0, 0,
  0, 0, 517983060310, 591146599030, 0, 728116696150, 0, 0, 0,
  0, 0, 0, 0, 591147570535, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662268106360, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700685051785,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9573004881, 15729124673, 18630613553, 23211909921, 27793175105, 32373941329, 36946736721,
  40926265905, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27793174850, 32373937474,
  36946663026, 40926265650, 45507564562, 0, 0, 0, 18541414819, 22567946659, 27131349411,
  0, 0, 40926265875, 45507564563, 0, 0, 0, 0, 23211909908,
  27793175060, 32373940564, 36946736724, 41391973652, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373941269, 36946650981, 41390712677, 45507293509, 0, 0, 0,
  0, 0, 0, 32373940566, 36946723158, 40921928790, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946662439, 41391756647, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41390785144, 43792815736,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43777271689, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450744370, 1737073426,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737073429
]⟩

private def group49_seed61 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038559, group49_pathWords61, 3, [1, 4, 5]⟩
  ears := ⟨#[

]⟩
  edges := 30
  validPaths := (show group49_pathWords61.checked 17901559038559 = true from checked_of_cells (cells := group49_pathCells61) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells62 : List (Option (WordWitness 10)) := [
  none, some w65, none, some w3, none, some w797, none, some w721, none, some w13, none, none,
  some w26, some w2, some w824, some w1491, none, some w31665, none, some w12, none, none, none, none,
  none, some w458, none, none, none, some w56, none, none, none, none, some w27, some w30528,
  none, some w3311, none, some w1781, none, none, none, none, none, some w31, none, some w4649,
  none, none, none, none, none, none, none, none, some w34, some w19690, none, some w32986,
  none, none, none, none, none, none, none, some w39, none, none, none, none,
  none, none, none, none, none, none, some w47, none, none, none, none, none,
  none, none, none, none, none, some w52, none, none, none, none, none, none,
  none, none, none, none, none, some w17999, none, some w139, none, some w6459, none, none,
  none, some w449, none, none, none, some w51, none, some w1845, none, none, none, some w88,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w82, none, none, none, some w3550, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, some w2903, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, some w11037, none, some w2524,
  none, some w149, none, none, none, some w2165, none, none, none, some w6835, none, some w312,
  none, none, none, some w1641, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w1569, none, none, none, some w3054,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group49_pathWords62 : PathTable 10 := ⟨#[
  0, 153168078145, 0, 298089816865, 0, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 251665994770, 298089816850, 371390559250, 444690810130, 0, 591149487730,
  0, 728121033490, 0, 0, 0, 0, 0, 434884807075, 0,
  0, 0, 728121032995, 0, 0, 0, 0, 371390558740, 434101590580,
  0, 591147787540, 0, 728121020980, 0, 0, 0, 0, 0,
  444690800965, 0, 591149475685, 0, 0, 0, 0, 0, 0,
  0, 0, 517983048790, 591149732470, 0, 728116707670, 0, 0, 0,
  0, 0, 0, 0, 591147386215, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662265157240, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 700637865865,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306449, 0, 18630613553, 0, 27793175633, 0, 0,
  0, 45507564593, 0, 0, 0, 18630613554, 0, 27793175570, 0,
  0, 0, 45507564562, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  27793175060, 0, 0, 0, 45507563828, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 663331649, 0, 1135183649, 0, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 1094359154, 0, 1737073426,
  0, 0, 0, 2844222738, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073428, 0, 0, 0, 2844205844, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group49_seed62 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038575, group49_pathWords62, 2, [0, 1, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 29
  validPaths := (show group49_pathWords62.checked 17901559038575 = true from checked_of_cells (cells := group49_pathCells62) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group49_pathCells63 : List (Option (WordWitness 10)) := [
  none, some w9, some w1, some w3, some w78, some w797, none, some w721, none, some w13, none, none,
  none, some w2, none, some w1491, none, none, none, some w12, none, none, none, some w1026,
  none, none, none, none, none, some w0, none, none, none, none, some w7, some w6191,
  none, some w6207, none, some w667, none, none, none, none, none, some w1800, none, none,
  none, none, none, none, none, none, none, none, some w2908, some w19690, none, some w32988,
  none, none, none, none, none, none, none, some w2914, none, none, none, none,
  none, none, none, none, none, none, some w2921, none, none, none, none, none,
  none, none, none, none, none, some w2924, none, none, none, none, none, none,
  none, none, none, none, none, some w17999, some w6887, some w139, some w14, some w448, some w1690, some w4359,
  some w80, some w41, none, none, some w436, some w51, some w15, some w4145, some w4351, some w3842, some w85, some w1132,
  none, none, none, some w2742, none, some w2885, none, none, some w16, some w6531, none, none,
  none, none, some w73, some w22, some w895, some w407, some w1225, some w1131, none, none, none, none,
  none, some w400, some w10190, some w284, none, some w30033, none, none, none, none, none, none,
  some w479, some w13038, some w28553, some w2903, none, none, none, none, none, none, none, some w28095,
  some w13134, none, none, none, none, none, none, none, none, none, some w28761, some w13184,
  none, none, none, none, none, none, none, none, none, some w29292, none, none,
  none, none, none, none, none, none, none, none, none, none, none, some w2524,
  none, some w149, none, none, none, some w2165, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w472, none, none, none, some w11185,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, some w6084
]
private def group49_pathWords63 : PathTable 10 := ⟨#[
  0, 156069567025, 251665994785, 298089816865, 371390559265, 434926880545, 0, 591149754145, 0,
  728121033505, 0, 0, 0, 298089816850, 0, 444690810130, 0, 0,
  0, 728121033490, 0, 0, 0, 283826948515, 0, 0, 0,
  0, 0, 728121033235, 0, 0, 0, 0, 371390558500, 434121574180,
  0, 591146608420, 0, 728121021220, 0, 0, 0, 0, 0,
  444690809365, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 517983183190, 591149732470, 0, 728116769110, 0, 0, 0,
  0, 0, 0, 0, 591149536615, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 662299563640, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 701188368265,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10613306449, 15729108049, 18630613553, 23211909921, 27793175585, 32373941329, 36946736721,
  40926266145, 45507564577, 0, 0, 15729124626, 18630613554, 23211909906, 27132598386, 32373949714,
  36946663026, 40926266130, 45507563826, 0, 0, 0, 18541414819, 0, 27131349411,
  0, 0, 40926265875, 45507298579, 0, 0, 0, 0, 23211909924,
  27793174820, 32373940564, 36946736724, 40926253860, 45507563812, 0, 0, 0, 0,
  0, 27793175061, 32373948949, 36946650981, 0, 45507298069, 0, 0, 0,
  0, 0, 0, 32373940566, 36946846038, 40922001750, 45507293526, 0, 0,
  0, 0, 0, 0, 0, 36946858279, 41393722727, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41393918584, 43824273016,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  43827406729, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1135183649, 0, 1737073441, 0,
  0, 0, 2739234593, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1737073444, 0, 0, 0, 2736088868, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2844205398
]⟩

private def group49_seed63 : CliqueBoxSeed 10 3 7 8 (by decide) where
  report := ⟨17901559038583, group49_pathWords63, 3, [0, 3, 5, 9]⟩
  ears := ⟨#[

]⟩
  edges := 47
  validPaths := (show group49_pathWords63.checked 17901559038583 = true from checked_of_cells (cells := group49_pathCells63) (by decide) (by decide +kernel))
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch1 : Array (CliqueBoxSeed 10 3 7 8 (by decide)) :=
  #[group49_seed0, group49_seed1, group49_seed2, group49_seed3, group49_seed4, group49_seed5, group49_seed6, group49_seed7, group49_seed8, group49_seed9, group49_seed10, group49_seed11, group49_seed12, group49_seed13, group49_seed14, group49_seed15, group49_seed16, group49_seed17, group49_seed18, group49_seed19, group49_seed20, group49_seed21, group49_seed22, group49_seed23, group49_seed24, group49_seed25, group49_seed26, group49_seed27, group49_seed28, group49_seed29, group49_seed30, group49_seed31, group49_seed32, group49_seed33, group49_seed34, group49_seed35, group49_seed36, group49_seed37, group49_seed38, group49_seed39, group49_seed40, group49_seed41, group49_seed42, group49_seed43, group49_seed44, group49_seed45, group49_seed46, group49_seed47, group49_seed48, group49_seed49, group49_seed50, group49_seed51, group49_seed52, group49_seed53, group49_seed54, group49_seed55, group49_seed56, group49_seed57, group49_seed58, group49_seed59, group49_seed60, group49_seed61, group49_seed62, group49_seed63]

end RamseyC11.CliqueProfiles.Ear3Length8
end
