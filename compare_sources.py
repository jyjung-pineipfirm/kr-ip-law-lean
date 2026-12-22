"""Pin the passages compared in Compare.lean, in Korea and in the other four offices.

Korean provisions reuse the published corpus. Every other row is one passage cut from an
official page between two printed anchors, with an operative phrase that has to be inside it.
A changed digest means that the passage has to be read again. It does not say that the law
changed, and it says nothing about whether the comparison itself is right.
"""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import gzip
from hashlib import sha256
from html import unescape
import re
import time
from urllib.parse import quote
from urllib.request import Request, urlopen
from lxml import etree, html
from extract import HERE, LAWS, ROOT, digest, fetch, parse, query, require, tidy
from logic_sources import MANUAL, MANUAL_SHA
from mirrors import arguments, deliver
from pct import BASE, wipo
from snapshot import table

READ = '2026-12-22'  # the day an undated page was read
AGENT = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64)'  # the bill site answers shorter names with an empty page

# law:article:paragraph[:item]  (zero as in nodes.tsv)
MAIN = {
    'K01': 'P:47:2 P:54:1 P:54:2 P:55:1:1 U:11:0 D:51:2 D:51-3:1',
    'K02': 'P:47:2 P:54:1 P:54:2 Pr:99-2:1:1 Pr:99-2:1:2 Pr:99-2:2',
    'K03': 'P:127:0:1 P:127:0:2',
    'K04': 'P:118:1 P:118:2 P:118:3',
    'K05': 'P:136:8 P:132-3:3 P:133-2:4 P:119:1 P:215:0 P:118:1 P:100:4 P:102:1 I:10:1',
    'K06': 'P:88:1 P:89:1 P:90:2 P:92-5:2',
    'K07': 'P:132-2:1 P:132-2:1:1 P:132-2:1:2 P:132-2:2 P:87:3:7 P:133:1 P:133:1:1 P:63-2:0',
    'K08': 'P:54:1 P:55:3 P:96:1:3 P:98:0 P:103:0 P:105:1 P:129:0 D:51:1 D:100:0',
    'K09': 'P:201:1 P:201:4 P:17:0 P:23:2 P:24:0',
    'K10': 'P:163:0',
    'K11': 'P:2:0:3 P:94:2 D:2:0:7 T:2:1:11',
    'K12': 'P:30:1 P:30:1:1 P:30:1:2 P:54:1 P:55:3',
    'K13': ('P:17:0 P:17:0:1 P:67-3:1 P:81-3:1 P:132-17:0 P:67-2:1 P:54:5 P:54:6 P:59:5 '
            'P:42-2:3 P:42-3:4 P:201:4 P:206:3 P:16:2 P:81-3:3 P:23:2 P:24:0 D:51:5 Pr:9-4:3'),
    'K14': 'P:16:2 P:67-3:1 P:67-3:2 P:81-3:4 P:81-3:5 P:81-3:6 P:181:1 P:182:0 T:77:3',
    'K15': 'I:12:0 I:13:1 I:13:2 I:13:3 Id:7:0 P:38:1 P:99-2:1',
    'K16': 'I:16-2:4 I:16-2:5 I:16-2:8 Id:7-3:3 P:101:1:1 P:38:4',
    'K17': 'P:34:0 P:35:0 P:62:0:2 P:133:1:2 P:99-2:1 P:63-2:0 P:38:4 P:30:1:2',
    'K18': 'P:66-2:1 P:66-2:3 P:66-2:4 P:66-2:6 P:47:2 P:136:12 P:136:13',
    'K19': 'P:135:1 P:135:2 P:133:1',
    'K20': 'P:127:0:1 P:2:0:3',
    'K21': ('P:51:3 P:47:1:3 P:67-2:1 P:67-2:1:2 P:67-2:3 P:170:1 P:52:1:2 U:11:0 U:15:0 '
            'D:49:1 D:49:2 D:49:3 D:119:0 D:64:1 D:48:4:3 '
            'T:42:1 T:42:2 T:42:3 T:42:5 T:115:0 T:40:1:3 T:55-2:1'),
    'K22': 'P:136:2:1 P:136:2:2 P:136:7 P:132-13:2 P:132-3:1 P:133-2:1 P:159:1 P:186:1',
    'K23': 'A:2:0 A:8:0 P:186:1',
}

HISTORY = (
    ('K01', 'D', '19494', ('제51조의3', '우선권 주장 기간의 연장')),
    ('K06,K20', 'P', '20700', ('제92조의5제2항에 따라', '제127조제1호 및 제2호 중')),
    ('K07,K15', 'P', '14035', ('제132조의2(특허취소신청) ① 누구든지',
                              '제99조의2의 개정규정은 이 법 시행 이후 설정등록된 무권리자의 특허권부터 적용한다')),
    ('K08', 'P', '11117', ('제26조를 삭제한다',)),
    ('K11', 'P', '16804', ('그 방법의 사용을 청약하는 행위', '제94조 제목 외의 부분')),
    ('K13', 'P', '18505', ('제67조의3제1항 각 호 외의 부분 본문 중 "책임질 수 없는 사유"를 "정당한 사유"로',)),
    ('K13', 'P', '21955', ('고의로 특허료를 내지 아니하였거나', '추가납부기간 또는 보전기간이 만료된 건부터')),
    ('K13', 'F', '2182', ('특허출원ㆍ특허권의 회복수수료', '100만원을 더한 금액')),
    ('K15', 'I', '20197', ('이 법 시행 이후 직무발명한 경우부터',)),
    ('K18', 'P', '18409', ('그 직권보정은 처음부터 없었던 것으로 본다',)),
    ('K21', 'P', '6411', ('"제132조의3 또는 제132조의4"를 "제132조의3"으로',
                          '제132조의3의 규정에 의한 특허거절결정에 대한 심판에서 다투는 경우에는')),
    ('K21', 'P', '9381', ('제67조의2에 따른 재심사의 청구가 있는 경우 그 청구 전에 한 각하결정은 제외한다',)),
    ('K22', 'P', '14035', ('특허취소신청이 특허심판원에 계속 중인 때부터 그 결정이 확정될 때까지의 기간',
                           '특허무효심판 또는 정정의 무효심판이 특허심판원에 계속 중인 기간')),
)

CASES = (
    ('K03', '2007후3356', '실용적인 다른 용도가 없어야'),
    ('K07', '2017후2819', '실시권자'),
    ('K10', '2012후1057', '추가적, 보충적으로 결합하여'),
    ('K13', '2007다37219', '책임질 수 없는 사유'),
    ('K19,K23', '2010다95390', '권리남용'),
    ('K19', '2012후4162', '진보성'),
    ('K19', '2016후366', '자유실시기술'),
    ('K19', '2010후289', '아무런 관련이 없다'),
    ('K20', '2014다42110', '국내에서'),
    ('K20', '2025다202970', '국내에서의 생산'),
    ('K22', '2016후2522', '재심사유가 있다고 볼 수 없다'),
    ('K23', '2010다108104', '심결취소소송으로 한정되고'),
)
BILLS = (
    ('K01', '2222678', '2026-11-11', '고의가 아닌 경우에는'),
    ('K05', '2223731', '2026-12-08', '통상실시권자의 동의 요건을 삭제'),
    ('K13', '2222678', '2026-11-11', '통지와 함께 추가 서류 제출 기회를 부여하고'),
    ('K15', '2212907', '2025-09-11', '직무발명에 대한 권리를 제3자에게 양도하여서는 아니됨'),
    ('K22', '2214307', '2025-11-17', '별도의 정정심판 청구로 인한 특허분쟁의 장기화를 방지'),
    ('K22', '2223731', '2026-12-08', '심결예고제도를 도입'),
    ('K23', '2105075', '2020-11-06', '변호사와 공동으로 소송대리인이 될 수 있도록'),
    ('K23', '2202604', '2024-08-07', '변호사가 같은 의뢰인으로부터 수임하고 있는 사건에 한정'),
    ('K23', '2210297', '2025-05-01', '법원의 허가를 받는 경우'),
)
BILL_FILE = 'https://opinion.lawmaking.go.kr/better/atchFile/download/'
REFERER = {'Referer': 'https://opinion.lawmaking.go.kr/'}  # without it the attachment comes back empty
RELEASE = 'https://m.korea.kr/briefing/pressReleaseView.do?newsId=156768181'

# topic, PCT page, headings used
PCT = (
    ('K01', 'r26bis', 'r26bis.3'),
    ('K01', 'r49ter', 'r49ter.1 r49ter.2'),
    ('K02', 'r20', 'r20.5 r20.8'),
    ('K09', 'a48', 'a48(2)'),
    ('K09', 'r49', 'r49.6'),
    ('K09', 'r82bis', 'r82bis.2'),
)
TABLE = 'https://www.wipo.int/en/web/pct-system/texts/reservations/res_incomp'
FIVE = {'KR', 'US', 'EP', 'JP', 'CN'}
# Rules under which an office of the five still keeps a notification of incompatibility.
KEPT = {'20.8(a)': 'KR', '20.8(a-bis)': 'KR', '20.8(b)': 'KR', '20.8(b-bis)': 'KR',
        '26bis.3(j)': 'KR', '49.6(f)': 'CN KR', '49ter.1(g)': 'KR', '49ter.2(h)': 'KR'}

USC = 'https://www.govinfo.gov/content/pkg/USCODE-2024-title35/html/USCODE-2024-title35-{}.htm'
USC28 = 'https://www.govinfo.gov/content/pkg/USCODE-2024-title28/html/USCODE-2024-title28-partV-chap111-sec1654.htm'
CFR = 'https://www.ecfr.gov/api/renderer/v1/content/enhanced/2026-12-01/title-37?part={}&section={}'
PROPOSED = 'https://www.govinfo.gov/content/pkg/FR-2025-10-17/html/2025-19580.htm'
REISSUE = 'https://www.govinfo.gov/content/pkg/FR-2019-04-22/html/2019-08022.htm'
EPC = 'https://www.epo.org/en/legal/epc/2020/{}.html'
EPO = 'https://www.epo.org/en/boards-of-appeal/decisions/{}ex1'
CELEX = 'http://publications.europa.eu/resource/celex/'
XHTML = {'Accept': 'application/xhtml+xml', 'Accept-Language': 'eng'}
GERMAN = 'https://www.gesetze-im-internet.de/'
UK = 'https://www.legislation.gov.uk/ukpga/1977/37/section/33'
EGOV = 'https://laws.e-gov.go.jp/api/2/law_data/{}?response_format=xml'
JP_LAW, JP_RULE = '334AC0000000121_20260624_508AC0000000046', '335M50000400010_20260521_508M60000400043'
JP_ATTORNEY = '412AC0000000049_20260521_504AC0000000048'
JP_BOOKS = {'特許法': JP_LAW, '施行規則': JP_RULE, '弁理士法': JP_ATTORNEY}
DECREE = 'https://www.gov.cn/zhengce/content/202312/content_6921633.htm'
STATUTE = 'https://www.cnipa.gov.cn/art/2020/11/23/art_97_155167.html'
COURT = 'https://www.court.gov.cn/xinshidai/xiangqing/282641.html'
CIVIL, ADMINISTRATIVE = ('https://www.court.gov.cn/fabu/xiangqing/353651.html',
                         'https://www.court.gov.cn/zixun/xiangqing/80342.html')
PARIS = 'https://www.wipo.int/wipolex/en/text/288514'
PLT = 'https://www.wipo.int/wipolex/en/text/494543'
ACCESSION = 'https://www.kipo.go.kr/ko/kpoBultnDetail.do?menuCd=SCD0200618&ntatcSeq=20703&aprchId=BUT0000029&sysCd=SCD02'
REASONS = 'https://www.law.go.kr/LSW/lsRvsRsnListP.do?chrClsCd=010202&lsId={}&lsRvsGubun=all'
GAZETTE = 'https://www.law.go.kr/LSW/admRulInfoR.do?admRulSeq=2100000283678'
PROCEDURE = 'https://www.law.go.kr/LSW/lsInfoR.do?lsiSeq={}&efYd={}&chrClsCd=010202&ancYnChk=0'

# topic, office, passage, version, address, first words, words after the end, operative phrase
PASSAGES = (
    # Korea: published reasons for six amendments, the general time-limit rule that patents are excluded from,
    # and two rules below the Acts
    ('K07', 'kr', '개정이유 제14035호', '2016-02-29', REASONS.format('001455'), '[법률 제14035호, 2016. 2. 29., 일부개정]', '<법제처 제공>',
     '선행기술정보에 기초한 특허취소사유로'),
    ('K11', 'kr', '개정이유 제16804호', '2019-12-10', REASONS.format('001455'), '[법률 제16804호, 2019. 12. 10., 일부개정]', '<법제처 제공>',
     '소프트웨어 산업의 위축을 방지하기 위하여'),
    ('K13', 'kr', '개정이유 제18505호', '2021-10-19', REASONS.format('001455'), '[법률 제18505호, 2021. 10. 19., 일부개정]', '<법제처 제공>',
     '회복요건을 합리적인 기준으로 완화'),
    ('K18', 'kr', '개정이유 제18409호', '2021-08-17', REASONS.format('001455'), '[법률 제18409호, 2021. 8. 17., 일부개정]', '<법제처 제공>',
     '출원인이 의도하지 않은 권리 발생을 방지하기 위하여'),
    ('K21', 'kr', '개정이유 제9381호', '2009-01-30', REASONS.format('001455'), '[법률 제9381호, 2009. 1. 30., 일부개정]',
     '특허법 [시행 2008. 12. 26.]',
     '특허를 받을 기회를 최대한 보장해 줄 수 있게 재심사 청구제도를 도입하며'),
    ('K15', 'kr', '개정이유 제20197호', '2024-02-06', REASONS.format('000312'), '[법률 제20197호, 2024. 2. 6., 일부개정]', '<법제처 제공>',
     '발명을 완성한 때부터 사용자 등에게 승계되도록 규정하며'),
    ('K16', 'kr', '특허권 등의 등록령 제15조', '2025-10-01', PROCEDURE.format(277549, 20251001),
     '제15조(등록 신청인)', '제16조(', '등록권리자가 단독으로 신청할 수 있다'),
    ('K18', 'kr', '특허법 시행령 제19조제2항', '2026-12-21', PROCEDURE.format(291085, 20261221),
     '② 법 제87조제3항제8호에서', '③ 공개특허공보에는', '법 제66조의2에 따른 직권보정에 관한 사항'),
    ('K19', 'kr', '대법원 2007후2766', '2007-10-11', 'https://www.law.go.kr/' + quote('판례/(2007후2766)'),
     '특허권의 권리범위확인은 등록된 특허권을 중심으로', '위 법리와 기록에 비추어', '적법하다고 할 것이다'),
    ('K18', 'kr', '공보발행업무 취급규정 제12조·제13조', '2026-09-23', GAZETTE,
     '제12조(정정공보 게재대상)', '제14조(공시송달사항의 게재)', '정정을 의뢰받은 사항'),
    ('K01,K09,K13', 'kr', '행정절차법 제16조', '2023-03-24', PROCEDURE.format(239291, 20230324),
     '제16조(기간 및 기한의 특례)', '제2장 처분', '그 사유가 끝나는 날까지 기간의 진행이 정지된다'),
    ('K01,K09,K13', 'kr', '행정절차법 시행령 제2조', '2023-08-01', PROCEDURE.format(253247, 20230801),
     '제2조(적용제외)', '제2장 당사자등', '「특허법」, 「실용신안법」, 「디자인보호법」, 「상표법」에 따른 사정ㆍ결정ㆍ심결, 그 밖의 처분에 관한 사항'),
    ('K23', 'kr', '민사소송법 제24조', '2026-10-02', PROCEDURE.format(290113, 20261002),
     '제24조(지식재산권 등에 관한 특별재판적)', '제25조(', '지방법원의 전속관할로 한다'),
    ('K23', 'kr', '민사소송법 제87조', '2026-10-02', PROCEDURE.format(290113, 20261002),
     '제87조(소송대리인의 자격)', '제88조(', '변호사가 아니면 소송대리인이 될 수 없다'),
    ('K23', 'kr', '법원조직법 제28조의4', '2026-10-02', PROCEDURE.format(290233, 20261002),
     '제28조의4(심판권)', '제3장 지방법원', '제24조제2항 및 제3항에 따른 사건의 항소사건'),
    ('K23', 'kr', '헌재 2010헌마740', '2012-08-23', 'https://www.law.go.kr/' + quote('헌재결정례/(2010헌마740)'),
     '【결정요지】', '【심판대상조문】', '입법재량의 범위 내'),
    ('K08', '-', 'Paris Convention 4B', 'Stockholm 1967', PARIS,
     'B. Consequently, any subsequent filing', 'C. (1) The periods of priority', 'cannot give rise to any third-party right'),
    ('K08', '-', '한·중·일 선사용권 비교표 안내', '2016-12-19',
     'https://www.jpo.go.jp/news/kokusai/nityukan/nicchukan_senshiyou_hikaku.html',
     '日本国特許庁（JPO）、韓国特許庁（KIPO）', '「先使用権制度比較表」（英文）', '先使用権制度の比較表を作成しました'),
    # The Patent Law Treaty, which Korea has said it will join by 2029
    ('K01,K02,K09,K13', 'kr', '특허법조약 가입 추진 발표', '2025-12-01', ACCESSION,
     '2029년 특허법 조약 가입으로 기존', '첨부파일', '우선권기간 등 기간을 준수하지 못한 경우에 구제수단을 마련한다'),
    ('K09', '-', 'PLT Art. 3(1)(b)', '2000-06-01', PLT,
     '(b) Subject to the provisions of the Patent Cooperation Treaty, the provisions of this Treaty', '(2) [Patents]',
     'time limits applicable under Articles 22 and 39(1)'),
    ('K02', '-', 'PLT Art. 5(6)', '2000-06-01', PLT,
     '(6) [Filing Date Where Missing Part of Description', '(7) [Replacing Description',
     'claims the priority of an earlier application'),
    ('K09,K13', '-', 'PLT Art. 12(1)', '2000-06-01', PLT,
     '(1) [Request] A Contracting Party shall provide that, where an applicant or owner has failed to comply with a '
     'time limit for an action in a procedure before the Office, and that failure has the direct', '(2) [Exceptions]',
     'that any delay was unintentional'),
    ('K01', '-', 'PLT Art. 13(2)', '2000-06-01', PLT,
     '(2) [Delayed Filing of the Subsequent Application]', '(3) [Failure to File a Copy',
     'shall restore the right of priority'),
    ('K13', '-', 'PLT R. 13(3)', '2006-01-01', 'https://www.wipo.int/wipolex/en/text/289512',
     '(3) [ Exceptions Under Article 12(2) ]', 'Rule 14', 'for an action before a board of appeal'),
    # United States
    ('K01,K08', 'us', '35 USC 119(a)', '2024', USC.format('partII-chap11-sec119'),
     '(a) An application for patent for an invention', '(b)(1) No application', 'additional 2 months if the delay'),
    ('K01', 'us', '37 CFR 1.55(c)', '2026-12-01', CFR.format(1, '1.55'),
     '(c) Delayed filing of subsequent application.', '(d) Time for filing priority claim', 'was unintentional'),
    ('K02', 'us', '37 CFR 1.57(b)', '2026-12-01', CFR.format(1, '1.57'),
     '(b) Subject to the conditions', '(c) Except as provided', 'inadvertently omitted'),
    ('K03', 'us', '35 USC 271(b)-(c)', '2024', USC.format('partIII-chap28-sec271'),
     '(b) Whoever actively induces', '(d) No patent owner', 'especially made or especially adapted'),
    ('K20', 'us', '35 USC 271(f)', '2024', USC.format('partIII-chap28-sec271'),
     '(f)(1) Whoever without authority supplies', '(g) Whoever without authority imports', 'outside of the United States'),
    ('K05', 'us', '37 CFR 1.172(a)', '2026-12-01', CFR.format(1, '1.172'),
     '(a) The reissue applicant', '(b) A reissue will be granted', 'written consent of all assignees'),
    ('K05', 'us', '35 USC 253(a)', '2024', USC.format('partIII-chap25-sec253'),
     '(a) In General.', '(b) Additional Disclaimer', 'make disclaimer of any complete claim'),
    ('K06', 'us', '35 USC 156(d)(1)', '2024', USC.format('partII-chap14-sec156'),
     '(d)(1) To obtain an extension', '(A) the identity of the approved product', 'sixty-day period'),
    ('K06', 'us', '35 USC 156(d)(5)(A)', '2024', USC.format('partII-chap14-sec156'),
     '(5)(A) If the owner of record of the patent', '(B) If the Director determines that', 'may extend beyond the expiration'),
    ('K06', 'us', '35 USC 156(f)(1)', '2024', USC.format('partII-chap14-sec156'),
     '(f) For purposes of this section:', '(2) The term "drug product"', 'medical device, food additive, or color additive'),
    ('K07', 'us', '35 USC 302', '2024', USC.format('partIII-chap30-sec302'),
     '§302. Request for reexamination', 'The request must be in writing', 'Any person at any time'),
    ('K07', 'us', '35 USC 311(b)', '2024', USC.format('partIII-chap31-sec311'),
     '(b) Scope.', '(c) Filing Deadline.', 'patents or printed publications'),
    ('K07', 'us', '35 USC 321(b)-(c)', '2024', USC.format('partIII-chap32-sec321'),
     '(b) Scope.', '(Added', '9 months after the date of the grant'),
    ('K08', 'us', '35 USC 273(a)', '2024', USC.format('partIII-chap28-sec273'),
     '(a) In General.', '(b) Burden of Proof.', 'at least 1 year before the earlier'),
    ('K09', 'us', '35 USC 371(d)', '2024', USC.format('partIV-chap37-sec371'),
     '(d) The requirements with respect to the national fee', '(e)', 'regarded as abandonment'),
    ('K09', 'us', '37 CFR 1.137(a)', '2026-12-01', CFR.format(1, '1.137'),
     '(a) Revival on the basis of unintentional delay.', '(b) Petition requirements.', 'was unintentional'),
    ('K10', 'us', '35 USC 315(e)(1)', '2024', USC.format('partIII-chap31-sec315'),
     '(e) Estoppel.', '(2) Civil actions', 'raised or reasonably could have raised'),
    ('K10', 'us', '35 USC 325(e)(1)', '2024', USC.format('partIII-chap32-sec325'),
     '(e) Estoppel.', '(2) Civil actions', 'raised or reasonably could have raised'),
    ('K10', 'us', '35 USC 325(d)', '2024', USC.format('partIII-chap32-sec325'),
     '(d) Multiple Proceedings', '(e) Estoppel.', 'the same or substantially the same prior art or arguments previously were'),
    ('K10', 'us', 'FR 2025-19580 § 42.108(e)', '2025-10-17', PROPOSED,
     '(e) Claims found valid in prior proceedings.', '(f) Parallel Litigation--',
     'Was found not unpatentable in a final written decision of the Board'),
    ('K14', 'us', '35 USC 41(c)(2)', '2024', USC.format('partI-chap4-sec41'),
     '(2) Effect on rights of others', '(d) Patent Search', 'after the 6-month grace period but prior to the acceptance'),
    ('K14', 'us', '35 USC 27', '2024', USC.format('partI-chap2-sec27'),
     'The Director may establish procedures', '(Added', 'revive an unintentionally abandoned application for patent'),
    ('K12', 'us', '35 USC 100(i)(1)', '2024', USC.format('partII-chap10-sec100'),
     '(i)(1) The term "effective filing date"', '(2) The effective filing date for', 'right of priority'),
    ('K12', 'us', '35 USC 102(b)(1)', '2024', USC.format('partII-chap10-sec102'),
     '(1) Disclosures made 1 year or less', '(2) Disclosures appearing', 'before the effective filing date'),
    ('K18', 'us', 'MPEP 1302.04', 'R-01.2024', 'https://www.uspto.gov/web/offices/pac/mpep/s1302.html',
     '1302.04 Examiner’s Amendments and Changes', '(A) Renumber the claims', 'approved by applicant'),
    ('K21', 'us', '37 CFR 1.114(d)', '2026-12-01', CFR.format(1, '1.114'),
     '(d) If an applicant timely files a submission and fee', '(e) The pro', 'the submission will be entered and considered'),
    ('K22', 'us', '84 FR 16654', '2019-04-22', REISSUE,
     'Thus, patent owners may avail themselves of a reissue application', 'Actions taken by the Office in response',
     'before, during, or after an AIA trial'),
    ('K22', 'us', '35 USC 315(d)', '2024', USC.format('partIII-chap31-sec315'),
     '(d) Multiple Proceedings', '(e) Estoppel', 'providing for stay, transfer, consolidation, or termination'),
    ('K23', 'us', '28 USC 1654', '2024', USC28,
     'In all courts of the United States', '(June 25, 1948', 'by the rules of such courts'),
    ('K23', 'us', '37 CFR 11.5(a)', '2026-12-01', CFR.format(11, '11.5'),
     '(a) Register of attorneys and agents.', '(b) Practice before the Office.',
     'to practice before the Office only in patent matters'),
    # Europe
    ('K01', 'ep', 'EPC Art. 122(1)', 'EPC 2020', EPC.format('a122'),
     '(1) An applicant for or proprietor', '(2)', 'in spite of all due care'),
    ('K14', 'ep', 'EPC Art. 122(5)', 'EPC 2020', EPC.format('a122'),
     '(5) Any person who, in a designated', '(6)', 'without payment'),
    ('K01,K09,K14', 'ep', 'EPC R. 136(1), (3)', 'EPC 2020', EPC.format('r136'),
     '(1) Any request for re-establishment', '(4) The department', 'within two months of expiry of that period'),
    ('K02', 'ep', 'EPC R. 56(3)', 'EPC 2020', EPC.format('r56'),
     'the application claims priority of an earlier application', '(4)', 'completely contained in the earlier application'),
    ('K03', 'ep', 'UPCA Art. 26', '2013-02-19', CELEX+'42013A0620%2801%29',
     'Article 26 Right to prevent the indirect use', 'Article 27 Limitations of the effects', 'relating to an essential element'),
    ('K08', 'ep', 'UPCA Art. 28', '2013-02-19', CELEX+'42013A0620%2801%29',
     'Article 28 Right based on prior use', 'Article 29 Exhaustion', 'right based on prior use'),
    ('K08', 'ep', 'PatG § 12(2)', READ, GERMAN+'patg/__12.html',
     '(2) Steht dem Patentinhaber ein Prioritätsrecht zu', 'zum Seitenanfang', 'die frühere Anmeldung maßgebend'),
    ('K04', 'ep', 'Patents Act 1977 (UK) s 33(1)-(3)', READ, UK, 'Effect of registration, etc., on rights in patents.',
     '(d) the death of the proprietor', 'did not know of the earlier transaction, instrument or event'),
    ('K04', 'ep', 'Ley 24/2015 (ES) art. 79.2', READ, 'https://www.boe.es/buscar/act.php?id=BOE-A-2015-8328',
     '2. Salvo en el caso previsto en el artículo 13.1, la transmisión, las licencias', '3. No podrán invocarse frente a terceros',
     'sólo surtirán efectos frente a terceros de buena fe'),
    ('K04', 'ep', 'PatG § 15(3)', READ, GERMAN+'patg/__15.html',
     '(3) Ein Rechtsübergang', 'zum Seitenanfang', 'berührt nicht Lizenzen'),
    ('K05', 'ep', 'EPC Art. 105a(1)', 'EPC 2020', EPC.format('a105a'),
     '(1) At the request of the proprietor', '(2)', 'limited by an amendment of the claims'),
    ('K05,K22', 'ep', 'EPC Art. 105a(2)', 'EPC 2020', EPC.format('a105a'),
     '(2) The request may not be filed', 'Inserted by the Act', 'while opposition proceedings'),
    ('K05', 'ep', 'EPC Art. 138(3)', 'EPC 2020', EPC.format('a138'),
     '(3) In proceedings before the competent court', 'Amended by the Act revising',
     'shall have the right to limit the patent by amending the claims'),
    ('K05', 'ep', 'EPC R. 80', 'EPC 2020', EPC.format('r80'),
     'Without prejudice to Rule 138', 'See decisions of the Enlarged', 'may be amended'),
    ('K06', 'ep', 'Reg. 469/2009 Art. 3', '2019-07-01', CELEX+'02009R0469-20190701',
     'Article 3 Conditions for obtaining a certificate', 'Article 4 Subject matter', 'protected by a basic patent in force'),
    ('K06', 'ep', 'Reg. 469/2009 Art. 7(1)', '2019-07-01', CELEX+'02009R0469-20190701',
     'Article 7 Application for a certificate', '2. Notwithstanding paragraph 1', 'within six months of the date'),
    ('K07,K10', 'ep', 'EPC Art. 99(1)', 'EPC 2020', EPC.format('a99'),
     '(1) Within nine months', '(2)', 'any person may give notice'),
    ('K07', 'ep', 'EPC Art. 100', 'EPC 2020', EPC.format('a100'),
     'Opposition may only be filed', 'See decisions/opinions', 'extends beyond the content of the application as filed'),
    ('K09,K14', 'ep', 'EPC Art. 121', 'EPC 2020', EPC.format('a121'),
     '(1) If an applicant fails to observe', '(3)', 'may request further processing'),
    ('K09', 'ep', 'EPC R. 135(1)', 'EPC 2020', EPC.format('r135'),
     '(1) Further processing under Article 121', '(2)', 'payment of the prescribed fee within two months'),
    ('K09', 'ep', 'EPC R. 160(1)', 'EPC 2020', EPC.format('r160'),
     '(1) If either the translation', '(2)', 'deemed to be withdrawn'),
    ('K12', 'ep', 'EPC Art. 55(1)', 'EPC 2020', EPC.format('a55'),
     '(1) For the application of Article 54', '(2)', 'six months preceding the filing'),
    ('K12', 'ep', 'G 3/98', '2000-07-12', EPO.format('g980003'),
     'is answered as follows:', 'Decisions of the Boards', 'the date of priority is not to be taken account of'),
    ('K17', 'ep', 'EPC Art. 61(1)', 'EPC 2020', EPC.format('a61'),
     '(1) If by a final decision', '(2)', 'file a new European patent application'),
    ('K17', 'ep', 'G 3/92', '1994-06-13', EPO.format('g920003'),
     'For these reasons, it is decided that:', 'Decisions of the Boards', 'it is not a pre-condition'),
    ('K15', 'ep', 'ArbnErfG § 6(2)', READ, GERMAN+'arbnerfg/__6.html',
     '(2) Die Inanspruchnahme gilt als erklärt', 'zum Seitenanfang', 'nach Eingang der ordnungsgemäßen Meldung'),
    ('K18', 'ep', 'EPC R. 71(3)-(6)', 'EPC 2020', EPC.format('r71'),
     'Before the Examining Division decides to grant', '(7)', 'if it gives its consent'),
    ('K21', 'ep', 'EPC R. 137(3)', 'EPC 2020', EPC.format('r137'),
     '(3) No further amendment may be made', '(4)', 'without the consent of the Examining Division'),
    ('K21', 'ep', 'RPBA Art. 12(6)', '2024-01-01', EPC.format('rpba'),
     '(6) The Board shall not admit requests, facts, objections or evidence which were not admitted', '(7)',
     'suffered from an error in the use of discretion'),
    ('K22', 'ep', 'EPC R. 93(1)', 'EPC 2020', EPC.format('r93'),
     '(1) The request for limitation or revocation shall be deemed not to have been filed', '(2)',
     'opposition proceedings in respect of the patent are pending'),
    ('K22', 'ep', 'PatG § 64(1)', READ, GERMAN+'patg/__64.html',
     '(1) Das Patent kann auf Antrag des Patentinhabers', '(2)', 'mit rückwirkender Kraft beschränkt'),
    ('K23', 'ep', 'UPCA Art. 48', '2013-02-19', CELEX+'42013A0620%2801%29',
     'Article 48 Representation', 'Article 49 Language of proceedings', 'European Patent Litigation Certificate'),
    ('K23', 'ep', 'PAO § 3(2)', READ, GERMAN+'patanwo/__3.html',
     '(2) Der Patentanwalt hat die berufliche Aufgabe', '(3) Der Patentanwalt ist ferner befugt',
     'in Verfahren wegen Erklärung der Nichtigkeit'),
    ('K23', 'ep', 'PAO § 4(1)', READ, GERMAN+'patanwo/__4.html',
     '(1) In Rechtsstreitigkeiten, in denen ein Anspruch', '(2)', 'ihrem Patentanwalt das Wort zu gestatten'),
    ('K23', 'ep', 'PatG § 113', READ, GERMAN+'patg/__113.html',
     'Vor dem Bundesgerichtshof müssen sich die Parteien', 'zum Seitenanfang', 'durch einen Rechtsanwalt oder einen Patentanwalt'),
    ('K23', 'ep', 'PatG § 143(3)', READ, GERMAN+'patg/__143.html',
     '(3) Von den Kosten', 'zum Seitenanfang', 'notwendigen Auslagen des Patentanwalts zu erstatten'),
    ('K23', 'ep', 'ZPO § 78(1)', READ, GERMAN+'zpo/__78.html',
     '(1) Vor den Landgerichten und Oberlandesgerichten', '(2) Behörden', 'durch einen Rechtsanwalt vertreten lassen'),
    # China
    ('K09,K13', 'cn', '细则 6', '2023-12-11', DECREE,
     '第六条 当事人因不可抗拒的事由', '第七条', '不适用专利法第二十四条、第二十九条、第四十二条、第七十四条'),
    ('K08,K12', 'cn', '细则 12', '2023-12-11', DECREE,
     '第十二条 除专利法第二十八条', '第十三条', '有优先权的，指优先权日'),
    ('K01', 'cn', '细则 36', '2023-12-11', DECREE,
     '第三十六条 申请人超出', '第三十七条', '有正当理由的'),
    ('K02', 'cn', '细则 45', '2023-12-11', DECREE,
     '第四十五条 发明或者实用新型专利申请缺少', '第四十六条', '以首次提交文件的递交日为申请日'),
    ('K02', 'cn', '细则 46', '2023-12-11', DECREE,
     '第四十六条 说明书中写有对附图的说明', '第四十七条', '附图之日为申请日'),
    ('K18', 'cn', '细则 57', '2023-12-11', DECREE,
     '第五十七条 发明专利申请人在提出实质审查请求时', '第五十八条', '明显错误'),
    ('K07', 'cn', '细则 69', '2023-12-11', DECREE,
     '第六十九条 依照专利法第四十五条', '第七十条', '第二十六条第三款、第二十六条第四款'),
    ('K10', 'cn', '细则 70', '2023-12-11', DECREE,
     '第七十条 专利权无效宣告请求不符合', '第七十一条', '以同样的理由和证据请求无效宣告'),
    ('K05,K22', 'cn', '细则 73', '2023-12-11', DECREE,
     '第七十三条 在无效宣告请求的审查过程中', '第七十四条', '专利权人可以修改其权利要求书'),
    ('K06', 'cn', '细则 81', '2023-12-11', DECREE,
     '第八十一条 依照专利法第四十二条第三款', '第八十二条', '该专利在有效期内'),
    ('K09', 'cn', '细则 120', '2023-12-11', DECREE,
     '第一百二十条 国际申请的申请人', '第一百二十一条', '32个月内'),
    ('K09', 'cn', '细则 122', '2023-12-11', DECREE,
     '第一百二十二条 国际申请有下列情形之一', '第一百二十三条', '不适用本细则第六条第二款的规定'),
    ('K01', 'cn', '细则 128', '2023-12-11', DECREE,
     '第一百二十八条 国际申请的申请日在优先权期限', '第一百二十九条', '受理局已经批准恢复优先权'),
    ('K12', 'cn', '专利法 24', '2020-10-17', STATUTE,
     '第二十四条 申请专利的发明创造', '第二十五条', '申请日以前六个月内'),
    ('K07', 'cn', '专利法 45', '2020-10-17', STATUTE,
     '第四十五条 自国务院专利行政部门', '第四十六条', '任何单位或者个人'),
    ('K08', 'cn', '专利法 75(二)', '2020-10-17', STATUTE,
     '（二）在专利申请日前已经制造相同产品', '（三）临时通过', '仅在原有范围内继续制造'),
    ('K03', 'cn', '法释〔2016〕1号 21 (2020)', '2020-12-29', COURT,
     '第二十一条 明知有关产品系专门用于实施专利', '第二十二条 对于被诉侵权人', '积极诱导他人实施了侵犯专利权的行为'),
    ('K04', 'cn', '法释〔2004〕20号 24 (2020)', '2020-12-29', COURT,
     '第二十四条 订立专利权转让合同或者专利申请权转让合同前', '第二十五条 专利实施许可包括', '不影响在合同成立前'),
    ('K21', 'cn', '细则 66', '2023-12-11', DECREE,
     '第六十六条 请求人在提出复审请求', '第六十七条', '可以修改专利申请文件'),
    ('K23', 'cn', '民诉法解释 87 (2022)', '2022-04-10', CIVIL,
     '第八十七条 根据民事诉讼法第六十一条第二款第三项规定', '第八十八条', '可以在专利纠纷案件中担任诉讼代理人'),
    ('K23', 'cn', '法释〔2018〕1号 33', '2018-02-06', ADMINISTRATIVE,
     '第三十三条根据行政诉讼法第三十一条第二款第三项规定', '第三十四条', '可以在专利行政案件中担任诉讼代理人'),
)

# topic, law, article, paragraph (0 whole article), operative phrase
JAPAN = (
    ('K01,K13', '特許法', '43_2', 1, '故意に'),
    ('K01', '施行規則', '27_4_2', 2, '優先期間の経過後二月'),
    ('K02', '特許法', '38_4', 4, '優先権の主張'),
    ('K03', '特許法', '101', 0, '課題の解決に不可欠なもの'),
    ('K04', '特許法', '99', 0, 'その発生後に'),
    ('K05', '特許法', '127', 0, '専用実施権者又は質権者'),
    ('K05', '特許法', '97', 1, '専用実施権者又は質権者'),
    ('K06', '特許法', '67', 4, '第六十七条の五第三項ただし書'),
    ('K06', '特許法', '67_5', 3, '満了後は、することができない'),
    ('K06', '特許法', '67_6', 0, '満了前六月の前日まで'),
    ('K07', '特許法', '113', 0, '何人も'),
    ('K07', '特許法', '123', 2, '利害関係人'),
    ('K08', '特許法', '26', 0, '条約に別段の定'),
    ('K08', '特許法', '79', 1, '特許出願の際現に'),
    ('K09,K13', '特許法', '184_4', 4, '故意に'),
    ('K10', '特許法', '167', 0, '当事者及び参加人は'),
    ('K11', '特許法', '2', 3, '電気通信回線を通じた提供'),
    ('K12', '特許法', '30', 1, '一年以内に'),
    ('K13', '特許法', '36_2', 4, '期間内に限り'),
    ('K13', '特許法', '36_2', 6, '故意に'),
    ('K13', '特許法', '43', 7, '期間内に限り'),
    ('K13', '特許法', '43', 8, '責めに帰することができない理由'),
    ('K13,K14', '特許法', '48_3', 5, '故意に'),
    ('K13', '特許法', '108', 4, '責めに帰することができない理由'),
    ('K13', '特許法', '112_2', 1, '故意に'),
    ('K13', '特許法', '121', 2, '責めに帰することができない理由'),
    ('K13', '特許法', '184_11', 4, '期間内に限り'),
    ('K13', '特許法', '184_11', 6, '故意に'),
    ('K14', '特許法', '48_3', 8, '善意に'),
    ('K14', '特許法', '112_3', 1, '回復の登録前'),
    ('K14', '特許法', '175', 1, '善意に'),
    ('K15', '特許法', '35', 3, 'その発生した時から'),
    ('K21', '特許法', '53', 3, '拒絶査定不服審判'),
    ('K21', '特許法', '17_2', 1, 'その審判の請求と同時にするとき'),
    ('K22', '特許法', '126', 2, '確定するまでの間は'),
    ('K22', '特許法', '164_2', 1, '審決の予告を当事者及び参加人に'),
    ('K22', '特許法', '120_5', 1, '特許の取消しの理由を通知し'),
    ('K22', '特許法', '120_5', 2, '前項の規定により指定された期間内に限り'),
    ('K23', '弁理士法', '2', 6, '回路配置に関する権利の侵害又は特定不正競争'),
    ('K23', '弁理士法', '5', 1, '補佐人として'),
    ('K23', '弁理士法', '6', 0, '訴訟代理人となることができる'),
    ('K23', '弁理士法', '6_2', 1, '弁護士が同一の依頼者から受任している事件に限り'),
    ('K23', '弁理士法', '6_2', 2, '弁護士とともに出頭しなければならない'),
    ('K23', '弁理士法', '6_2', 3, '単独で出頭することができる'),
    ('K23', '弁理士法', '15_2', 1, 'を修了した弁理士に対し'),
)

# topic, office, key, version, address, SHA-256 of the file
FILES = (
    ('K06,K08,K09,K11,K12,K13,K17,K18,K21', 'kr', 'MOIP 심사기준',
     '20260312 PDF 79,80,86,89,96,97,143,144,175,248,448,505,515,516,517,518,577,624,767,769,774,791,797', MANUAL, MANUAL_SHA),
    ('K21', 'kr', 'MOIP 상표심사기준', '20251210 PDF 122',
     'https://www.moip.go.kr/ko/kpoContFileDown.do?seq=7&fileNum=1',
     '3eb9f532ccddad69813fc000cfe42f0735aba91ca60de9e670ccb8855bd53053'),
    ('K05,K22', 'kr', '의안 2223731호 위원회의결안', '2026-11-26 HWP', BILL_FILE+'16218641',
     '9a175dca116d26c9312ecb083ac6941908ce0810e0bd740e19cbaeb49cf69da8'),
    ('K22', 'kr', '의안 2214307호 검토보고서', '2026-03 HWP', BILL_FILE+'10469317',
     '97db45ea17e47b7443369dd0245c434b33e06734dc187a0d5711f95cbba88b57'),
    ('K22', 'kr', '의안 2223731호 법사위 검토보고서', '2026-12-08 HWP', BILL_FILE+'16208409',
     '450fc1d1f99423868aae0964b150d1191b65ab30b9b4d1a3d76d2febeb88bd6d'),
    ('K23', 'kr', '의안 2105075호 검토보고서', '2021-02 HWP', BILL_FILE+'4944517',
     '20c25159da7dbe7647c14645d688b7e79cb4e108cd3b18d738b9f36be9ca3bb5'),
    ('K23', 'kr', '의안 2202604호 원문', '2024-08-07 HWP', BILL_FILE+'7867439',
     'bd1d7b32cfbfe50ab3e17abed1433b61e69052a07ba832ec5f032e491d94918e'),
    ('K23', 'kr', '의안 2210297호 원문', '2025-05-01 HWP', BILL_FILE+'7962021',
     'a3c2803c2bd8ada38e84bca9dba0c4e9e41facf0c291905683e9614757f66176'),
    ('K03', 'kr', '특허법원 국제지식재산권법연구센터 연구보고서', '2022 PDF 28',
     'https://file.scourt.go.kr/dcboard/1652329368527_132248.pdf',
     '9fec5e851e1cfa00f226a47bcfa3268d91cb060190d4e5a9e88b60d74bb66a9f'),
    ('K15', 'kr', '2011다77313', '2014-11-13 PDF 12-14',
     'https://file.scourt.go.kr//AttachDownload?file=1416555408577_163648.pdf&path=001&downFile=2011%EB%8B%A477313.pdf',
     'ae86737785b3d03f0efb1edf0248bbd7e1832958245b097a008f4e6c1b542eea'),
    ('K19', 'kr', '2024후10436', '2025-09-11 PDF 5', 'https://www.scourt.go.kr/sjudge/1758070457206_095417.pdf',
     '77edf71749b1b7471fb877953e3732a0d261d1dec322ab49ca49f56d7898e7ca'),
    ('K20', 'kr', '2019다222782', '2019-10-17 PDF 6', 'https://www.scourt.go.kr/sjudge/1571622846339_105406.pdf',
     '531beb4fc245551e2b3d1015992e8775175d24fac3f9947f1d363129b287d37e'),
    ('K08', '-', 'Group B+ 선사용권 보고서', '2016-05-10 PDF 24',
     'https://link.epo.org/web/group_b_plus_sub-group_prior_user_rights_en.pdf',
     'ccc2506d9875959f1d06d47733bdae0966b60b6c362f7edf1d26e577d33a9b5c'),
    ('K08', '-', '한·중·일 선사용권 비교표', '2016-12 PDF 3',
     'https://www.jpo.go.jp/news/kokusai/nityukan/document/nicchukan_senshiyou_hikaku/comparativetable_jck_en.pdf',
     'caea34705cbb03e1918ebd2e372fc2edf9afdddd449f957de5c7d262d00da080'),
    ('K04', 'us', 'Datatreasury v. Wells Fargo', '2008-04-07 No. 2007-1317',
     'https://www.cafc.uscourts.gov/opinions-orders/07-1317.pdf', ''),
    ('K21', 'jp', '審査基準 第I部第2章第7節', READ+' PDF 6',
     'https://www.jpo.go.jp/system/laws/rule/guideline/patent/tukujitu_kijun/document/index/01_0207.pdf', ''),
    ('K18', 'jp', '審査ハンドブック 2002', READ,
     'https://www.jpo.go.jp/system/laws/rule/guideline/patent/handbook_shinsa/document/index/02.pdf', ''),
)


def squeeze(text):
    return re.sub(r'\s+', '', text)


def grab(cache, url, headers=None):
    """Return the bytes of one page. The cache name is a digest of the address."""
    path = cache / ('web-' + sha256(url.encode()).hexdigest()[:20])
    if not path.is_file():
        cache.mkdir(parents=True, exist_ok=True)
        for attempt in range(3):
            time.sleep(0.4 * (attempt + 1))
            try:
                with urlopen(Request(url, headers={'User-Agent': AGENT, **(headers or {})}), timeout=90) as r:
                    data = r.read()
                if data[:2] == b'\x1f\x8b':
                    data = gzip.decompress(data)
                require(len(data) > 800, url + ' short response')
                path.write_bytes(data)
                break
            except (OSError, ValueError):
                if attempt == 2:
                    raise
    return path.read_bytes()


def plain(data):
    """Printed text of a page without tags or white space. Some pages are not well-formed enough for lxml."""
    charset = re.search(rb'charset=["\']?([\w-]+)', data[:3000])
    text = data.decode(charset[1].decode() if charset else 'utf8', 'replace')
    text = re.sub(r'(?is)<(script|style|noscript)\b.*?</\1\s*>|<!--.*?-->', '', text)
    return squeeze(unescape(re.sub(r'<[^>]+>', '', text)))


def cut(text, start, stop, need, name):
    start, stop, need = map(squeeze, (start, stop, need))
    require(text.count(start) == 1, f'{name}: {text.count(start)} openings')
    begin = text.index(start)
    end = text.find(stop, begin + len(start))
    require(end > 0, name + ': no end')
    passage = text[begin:end]
    require(need in passage, name + ': operative phrase')
    require(len(passage) < 6000, name + ': passage too long')
    return digest(passage)


def article(root, number, paragraph, need, name):
    """One article or paragraph of the main provisions in the e-Gov XML."""
    found = [a for a in root.iter('Article') if a.get('Num') == number
             and not any(x.tag == 'SupplProvision' for x in a.iterancestors())]
    if paragraph:
        found = [p for a in found for p in a.findall('Paragraph') if p.get('Num') == str(paragraph)]
    require(len(found) == 1, name)
    text = squeeze(''.join(found[0].itertext()))
    require(need in text, name + ': operative phrase')
    return digest(text)


def notifications(data):
    """Offices of the five that keep a notification of incompatibility, rule by rule."""
    doc = html.fromstring(data.decode('utf8'))
    rows = [[tidy(c.text_content()) for c in r.xpath('./td|./th')] for r in doc.xpath('//table')[1].xpath('.//tr')]
    found, rule = {}, ''
    for cells in rows:
        if len(cells) > 1 and cells[0]:
            rule = re.match(r'[\da-z.]+(?:\([a-z-]+\))?', cells[0])[0]
        if len(cells) == 3 and cells[1] in FIVE:
            found.setdefault(rule, set()).add(cells[1])
    used = {k: ' '.join(sorted(found.get(k, ()))) for k in KEPT}
    require(used == KEPT, 'notifications changed: ' + str(used))
    return digest('|'.join(f'{k}={v}' for k, v in used.items()))


def provisions(cache, codes):
    """Provision texts of the statutes used here, each checked against its digest in sources.tsv."""
    with (HERE / 'sources.tsv').open(encoding='utf8') as f:
        expected = {r['id']: r['sha256'] for r in csv.DictReader(f, delimiter='\t')}
    texts = defaultdict(list)
    for code in codes:
        book = LAWS[code]
        nodes, lines, sha = parse(book, fetch(cache, code+'.htm', ROOT+'lsInfoR.do'+query(book)))
        require(sha == expected[code], code + ' differs from sources.tsv')
        for line in lines:
            if nodes.get(line.addr()) == 'live':
                texts[line.addr()].append(line.text)
    return {k: '\n'.join(v) for k, v in texts.items()}


def korean(cache):
    targets = [(topic, a + (':0' if a.count(':') == 2 else ''))
               for topic, group in MAIN.items() for a in group.split()]
    texts = provisions(cache, sorted({a.split(':')[0] for _, a in targets}))
    for topic, addr in targets:
        book = LAWS[addr.split(':')[0]]
        yield (topic, 'kr', 'article', addr, book['effective'],
               ROOT+'lsInfoP.do'+query(book), digest(texts[addr]))
    for topic, k, number, anchors in HISTORY:
        url = ROOT+'lsRvsDocListP.do?chrClsCd=010202&lsId='+LAWS[k]['lsid']+'&lsRvsGubun=all'
        found = []
        for h in fetch(cache, 'hist-'+k+'.html', url).xpath('//div[@class="subtit1"]'):
            if '제'+number+'호,' in h.text_content():
                body = tidy(h.getnext().getnext().text_content())
                if all(a in body for a in anchors):
                    found.append((topic, 'kr', 'amendment', k+':'+number, tidy(h.text_content()), url, digest(body)))
        require(len(found) == 1, 'check amendment ' + number)
        yield found[0]
    for topic, number, need in CASES:
        url = 'https://www.law.go.kr/' + quote(f'판례/({number})')
        yield (topic, 'kr', 'case', number, '대법원', url,
               cut(plain(grab(cache, url)), '【판시사항】', '【주 문】', need, number))
    for topic, number, day, need in BILLS:
        url = f'https://opinion.lawmaking.go.kr/gcom/nsmLmSts/out/{number}/detailRP'
        # Most bills repeat the heading as the first line of the reasons.
        text = plain(grab(cache, url)).replace('제안이유및주요내용' * 2, '제안이유및주요내용')
        require(f'제{number}호({day[:4]}.{int(day[5:7])}.{int(day[8:])}.)' in text, number)
        yield (topic, 'kr', 'bill', number, day, url,
               cut(text[text.index('바로보기의안원문'):], '제안이유및주요내용', '국회진행상황', need, number))
    yield ('K16', 'kr', 'release', '직무발명 제도개선 방안', '2026-06-25', RELEASE,
           cut(plain(grab(cache, RELEASE)), '전략① 대학·공공연의 직무발명 특허 규제', '아울러, 기술료 사용',
               '권리 이전 시점 불일치 문제를 특허법 기준으로 통일', 'press release'))


def abroad(cache):
    for topic, code, keys in PCT:
        url = BASE + ('articles/' if code[0] == 'a' else 'rules/') + code
        nodes, sha = wipo(fetch(cache, 'wipo-'+code+'.htm', url), code)
        require(all(nodes.get(k) == 'live' for k in keys.split()), 'check PCT ' + code)
        yield topic, '-', 'PCT', code, keys.replace(' ', ','), url, sha
    yield 'K01,K02,K09', '-', 'PCT', '부적합 통보', '2026-09-03', TABLE, notifications(grab(cache, TABLE))
    for topic, office, key, version, url, start, stop, need in PASSAGES:
        data = grab(cache, url, XHTML if url.startswith(CELEX) else None)
        yield topic, office, 'passage', key, version, url, cut(plain(data), start, stop, need, key)
    roots = {name: (rev, etree.fromstring(grab(cache, EGOV.format(rev)))) for name, rev in JP_BOOKS.items()}
    for topic, law, number, paragraph, need in JAPAN:
        rev, root = roots[law]
        key = f'{law} {number.replace("_", "の")}' + (f'({paragraph})' if paragraph else '')
        yield topic, 'jp', 'passage', key, rev.split('_')[1], EGOV.format(rev), article(root, number, paragraph, need, key)


def evidence(cache):
    web = {(p[4], p[4].startswith(CELEX)) for p in PASSAGES} | {(EGOV.format(r), False) for r in JP_BOOKS.values()}
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda x: grab(cache, x[0], XHTML if x[1] else None), sorted(web)))
    rows = [*korean(cache), *abroad(cache)]
    for topic, office, key, version, url, expected in FILES:
        sha = sha256(grab(cache, url, REFERER if url.startswith(BILL_FILE) else None)).hexdigest()
        require(not expected or sha == expected, key + ' changed')
        rows.append((topic, office, 'file', key, version, url, sha))
    rows.sort(key=lambda r: (r[0], ['kr', '-', 'us', 'ep', 'jp', 'cn'].index(r[1])))
    print(len(rows), 'source links,', sum(r[2] == 'article' for r in rows), 'to Korean provisions')
    return {'compare_evidence.tsv': table('topic office kind key version url sha256', rows)}


if __name__ == '__main__':
    args = arguments()
    deliver(evidence(args.cache), args.out)
