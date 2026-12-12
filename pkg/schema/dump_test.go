package schema

import (
	"strings"
	"testing"

	"eql/pkg/dialect"
)

func TestPGDump18(t *testing.T) {
	const ddl = `
-- PostgreSQL database dump
\restrict x1y2
SET statement_timeout = 0;
SELECT pg_catalog.set_config('search_path', '', false);
CREATE TABLE public.items (
    id integer NOT NULL,
    name character varying(255),
    serial_col bigint,
    tag text
);
ALTER TABLE public.items OWNER TO app;
ALTER TABLE public.items ALTER COLUMN id ADD GENERATED ALWAYS AS IDENTITY (
    SEQUENCE NAME public.items_id_seq START WITH 1 INCREMENT BY 1 NO MINVALUE NO MAXVALUE CACHE 1
);
CREATE SEQUENCE public.items_serial_col_seq;
ALTER TABLE ONLY public.items ALTER COLUMN serial_col SET DEFAULT nextval('public.items_serial_col_seq'::regclass);
COPY public.items (id, name) FROM stdin;
1	\N
2	'quote
3	DROP TABLE public.items;
\.
SELECT pg_catalog.setval('public.items_serial_col_seq', 1, true);
ALTER TABLE ONLY public.items ADD CONSTRAINT items_pkey PRIMARY KEY (id);
CREATE UNIQUE INDEX items_unique ON public.items USING btree (name) INCLUDE (tag) NULLS NOT DISTINCT;
\unrestrict x1y2
`
	s, warnings := mustParse(t, dialect.Postgres, strings.ReplaceAll(ddl, "\n", "\r\n"))
	if len(warnings) != 0 || len(s.Tables) != 1 || countConstraints(s, "items", ConstraintAutoInc) != 2 ||
		countConstraints(s, "items", ConstraintPrimaryKey) != 1 || countConstraints(s, "items", ConstraintUnique) != 1 ||
		s.IsNotNull("items", "serial_col") {
		t.Fatalf("dump: %+v %v", s, warnings)
	}
	if _, _, err := ParseDDL(dialect.Postgres, `COPY items FROM stdin;
1
\N
`); err == nil {
		t.Fatal("accepted truncated copy data")
	}
}

func TestMySQLDump80(t *testing.T) {
	const ddl = `
-- MySQL dump
/*!40101 SET @OLD_CHARACTER_SET_CLIENT=@@CHARACTER_SET_CLIENT */;
/*!50503 SET NAMES utf8mb4 */;
/*!40014 SET @OLD_FOREIGN_KEY_CHECKS=@@FOREIGN_KEY_CHECKS, FOREIGN_KEY_CHECKS=0 */;
DROP TABLE IF EXISTS items;
CREATE TABLE items (
  id bigint unsigned NOT NULL AUTO_INCREMENT,
  name varchar(128) NOT NULL,
  PRIMARY KEY (id),
  CONSTRAINT items_chk_1 CHECK ((id > 0)) /*!80016 NOT ENFORCED */
) ENGINE=InnoDB AUTO_INCREMENT=4 DEFAULT CHARSET=utf8mb4 COLLATE=utf8mb4_0900_ai_ci;
LOCK TABLES items WRITE;
/*!40000 ALTER TABLE items DISABLE KEYS */;
INSERT INTO items VALUES (1, 'x');
/*!40000 ALTER TABLE items ENABLE KEYS */;
UNLOCK TABLES;
DELIMITER ;;
/*!50003 CREATE*/ /*!50017 DEFINER=root@localhost*/ /*!50003 TRIGGER item_change BEFORE INSERT ON items FOR EACH ROW BEGIN SET NEW.name = 'DROP TABLE items;'; END */;;
DELIMITER ;
CREATE UNIQUE INDEX i ON items (name);
`
	s, w := mustParse(t, dialect.MySQL, ddl)
	if len(s.Tables) != 1 || len(w) != 2 || countConstraints(s, "items", ConstraintCheck) != 0 ||
		countConstraints(s, "items", ConstraintUnique) != 1 || !s.Tables[0].Columns[0].Unsigned {
		t.Fatalf("dump: %+v %v", s, w)
	}
}
